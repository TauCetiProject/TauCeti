/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Quotient
public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.Algebra.Module.Trace.Generation
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.Algebra.Homology.Ext.Efface
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic

/-!
# Generation by a tilting module

Over a left Noetherian ring, every finitely generated module in the positive right
Ext orthogonal of a classical tilting module `T` is a quotient of a finite sum of
copies of `T`. The reverse implication holds when the projective dimension is at
most one, even for a finitely generated quotient of an arbitrary product. In that
case the trace of `T` in any finitely generated module is the part in the Ext
orthogonal and the quotient receives only zero maps from `T`.

The generation argument only needs a finite coresolution of a separator. The
quotient and trace results only require vanishing of the first self-extension
group and projective dimension at most one.

## References

* S. Brenner and M. C. R. Butler, *Generalizations of the Bernstein–Gelfand–Ponomarev
  reflection functors*, Lecture Notes in Mathematics 832 (1980), 103–169.
* Y. Miyashita, *Tilting modules of finite projective dimension*, Mathematische
  Zeitschrift 193 (1986), 113–146, Section 1.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty CategoryTheory.Limits
  Opposite TauCeti

universe w v u

variable {A : Type u} [Ring A] [IsNoetherianRing A]

section Orthogonal

variable [HasExt.{w} (FGModuleCat.{v} A)] (T : FGModuleCat.{v} A) {M : FGModuleCat.{v} A}

/-- If a separator has a finite coresolution by `add T`, then `T` has full trace
in every object of its positive right Ext orthogonal. -/
theorem trace_eq_top_of_positiveExtRightOrthogonal {G : FGModuleCat.{v} A}
    (hG : IsSeparator G) (hc : (additiveClosure T).op.hasFiniteResolution (op G))
    (hM : (additiveClosure T).positiveExtRightOrthogonal.{w} M) :
    Module.trace A T M = ⊤ := by
  let p : M ⟶ of A (M ⧸ Module.trace A T M) := ofHom (Module.trace A T M).mkQ
  have hAdd : ∀ {X}, additiveClosure T X → ∀ f : X ⟶ M, f ≫ p = 0 := by
    intro X hX f
    apply (preadditiveCoyonedaObj_map_bijective hX _).1
    ext g
    -- The map of Hom(T, -) acts by postcomposition.
    exact (Category.assoc g f _).symm.trans ((comp_mkQ_trace (g ≫ f)).trans comp_zero.symm)
  -- A map from a coresolved object extends across the first term of its coresolution.
  have hCoresolution : ∀ {X}, (additiveClosure T).op.hasFiniteResolution X →
      ∀ f : X.unop ⟶ M, f ≫ p = 0 := by
    intro X hX f
    obtain ⟨_, hn⟩ := hasFiniteResolution_iff.1 hX
    cases hn with
    | zero _ h => exact hAdd h f
    | succ S _ hS h₂ h₁ =>
      rw [← (additiveClosure T).positiveExtRightOrthogonal_hasFiniteCoresolution] at hM
      have hK : (additiveClosure T).op.hasFiniteResolution.unop S.X₁.unop :=
        hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁
      obtain ⟨g, rfl⟩ := hS.unop.exists_f_comp_eq_of_ext_eq_zero
        (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 hM 0) hK) f
      rw [Category.assoc, hAdd h₂ g, comp_zero]
  have hp := (Preadditive.isSeparator_iff _).1 hG p (hCoresolution hc)
  have hzero : (Module.trace A T M).mkQ = 0 := congrArg (fun f ↦ f.hom.hom) hp
  rw [← (Module.trace A T M).ker_mkQ, hzero, LinearMap.ker_zero]

/-- For a module of projective dimension at most one with no first self-extensions,
every finitely generated quotient of an arbitrary product of copies of the module
belongs to its positive right Ext orthogonal. -/
theorem positiveExtRightOrthogonal_of_surjective_pi
    (hT : Subsingleton (Ext.{w} T T 1)) (hd : HasProjectiveDimensionLE T 1)
    {ι : Type*} (q : (ι → T) →ₗ[A] M) (hq : Function.Surjective q) :
    (additiveClosure T).positiveExtRightOrthogonal.{w} M := by
  refine positiveExtRightOrthogonal_iff.2 fun i ↦ extRightOrthogonal_additiveClosure_iff.2 ?_
  cases i with
  | succ i => exact HasProjectiveDimensionLT.subsingleton T 2 _ (by omega) _
  | zero =>
    -- Reindex by the coordinate functions of a section to stay in the module universe.
    choose x hx using hq
    let p := q.comp (LinearMap.funLeft A T fun i (m : M) ↦ x m i)
    have hp : Function.Surjective p := fun m ↦ ⟨fun a ↦ a m, hx m⟩
    obtain ⟨N, hN, hmap⟩ := _root_.Module.Finite.fg_top.exists_fg_map_eq_of_le_range
      (LinearMap.range_eq_top.mpr hp).ge
    have := _root_.Module.Finite.of_fg hN
    let r : of A N ⟶ M := ofHom (p.comp N.subtype)
    have hr : Function.Surjective (p.comp N.subtype) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype, hmap]
    have : Epi r := ConcreteCategory.epi_of_surjective r hr
    -- Lift the extension to the finite submodule, then represent it by a map from a kernel.
    refine subsingleton_of_forall_eq 0 fun α ↦ ?_
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₃ T (kernelSequence_shortExact r) α
      (n₁ := 2) rfl ((HasProjectiveDimensionLT.subsingleton T 2 2 le_rfl _).elim _ _)
    obtain ⟨_, e, _, he⟩ := β.exists_epi_mk₀_comp_eq_zero
    let hS := kernelSequence_shortExact e
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS (of A N) β he (n₀ := 0) rfl
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    -- Extend the coordinates separately, then compose their product with p.
    let l := N.subtype.comp a.hom.hom
    choose g hg using fun j : M → T ↦ hS.exists_f_comp_eq_of_ext_eq_zero
      (Y := T) (fun z ↦ hT.elim z 0) (ofHom ((LinearMap.proj j).comp l))
    let b : (ShortComplex.kernelSequence e).X₂ ⟶ M :=
      ofHom (p.comp (LinearMap.pi fun j ↦ (g j).hom.hom))
    have hb : (ShortComplex.kernelSequence e).f ≫ b = a ≫ r := by
      ext z
      apply congrArg p
      funext j
      exact congrArg (fun f ↦ f.hom.hom z) (hg j)
    rw [← hy]
    refine (Ext.comp_assoc_of_second_deg_zero hS.extClass (Ext.mk₀ a) (Ext.mk₀ r)
      (add_zero 1)).trans ?_
    rw [Ext.mk₀_comp_mk₀, ← hb, ← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc (Ext.mk₀ b)

/-- If `T` has projective dimension at most one and no self-extensions, its trace in any
`M` belongs to the positive right Ext orthogonal of `T`. The quotient receives only
zero maps from `T`. -/
theorem trace_decomposition (T M : FGModuleCat.{v} A)
    (hT : Subsingleton (Ext.{w} T T 1)) (hd : HasProjectiveDimensionLE T 1) :
    let S := quotientShortComplex M (Module.trace A T M)
    S.ShortExact ∧ (additiveClosure T).positiveExtRightOrthogonal.{w} S.X₁ ∧
      ∀ f : T ⟶ S.X₃, f = 0 := by
  intro S
  have hS := shortExact_quotientShortComplex M (Module.trace A T M)
  obtain ⟨_, q, hq⟩ := (Module.trace_eq_top_iff_exists_surjective A T _).1
    (Module.trace_trace A T M)
  have h₁ : (additiveClosure T).positiveExtRightOrthogonal.{w} S.X₁ :=
    T.positiveExtRightOrthogonal_of_surjective_pi hT hd q hq
  refine ⟨hS, h₁, fun f ↦ ?_⟩
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ T hS (Ext.mk₀ f) rfl
    (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 h₁ 0) (additiveClosure_self T) _)
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  exact (Ext.mk₀_eq_zero_iff f).1 (hx.symm.trans (by rw [comp_mkQ_trace, Ext.mk₀_zero]))

end Orthogonal

attribute [local instance] hasExt_of_enoughProjectives

variable {T M : FGModuleCat.{u} A}

/-- For a classical tilting module of projective dimension at most one, membership in
its positive right Ext orthogonal is equivalent to generation by a finite sum of copies
of the tilting module. -/
theorem IsClassicalTilting.positiveExtRightOrthogonal_iff_exists_surjective
    (hT : T.IsClassicalTilting) (hd : HasProjectiveDimensionLE T 1) :
    (additiveClosure T).positiveExtRightOrthogonal.{u} M ↔
      ∃ (n : ℕ) (q : (Fin n → T) →ₗ[A] M), Function.Surjective q := by
  constructor
  · intro hM
    exact (Module.trace_eq_top_iff_exists_surjective A T M).1
      (T.trace_eq_top_of_positiveExtRightOrthogonal.{u} (isSeparator A) hT.coresolution hM)
  · rintro ⟨_, q, hq⟩
    exact T.positiveExtRightOrthogonal_of_surjective_pi.{u} (hT.selfExt 0) hd q hq

end FGModuleCat
