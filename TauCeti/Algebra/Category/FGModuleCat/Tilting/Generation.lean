/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Quotient
public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.Algebra.Module.Trace.Generation
import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure

/-!
# Generation by a tilting module

Over a left Noetherian ring, every finitely generated module in the positive right
Ext orthogonal of a classical tilting module `T` is a quotient of a finite sum of
copies of `T`. The reverse implication holds when the projective dimension is at
most one. In that case the trace of `T` in any finite module is the part in the
Ext orthogonal and the quotient receives only zero maps from `T`.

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

variable {A : Type u} [Ring A] {T M : FGModuleCat.{v} A}

/-- Every map from the trace source is killed by the projection modulo its trace. -/
theorem comp_mkQ_trace (f : T ⟶ M) :
    f ≫ ofHom (Module.trace A T M).mkQ = 0 :=
  hom_ext ((Module.trace_le_ker_iff _).1 (Submodule.ker_mkQ _).ge f.hom.hom)

variable [IsNoetherianRing A]

section Orthogonal

variable [HasExt.{w} (FGModuleCat.{v} A)]

/-- If a separator has a finite coresolution by `add T`, then `T` has full trace
in every object of its positive right Ext orthogonal. -/
theorem trace_eq_top_of_positiveExtRightOrthogonal {G : FGModuleCat.{v} A}
    (hG : IsSeparator G) (hc : (additiveClosure T).op.hasFiniteResolution (op G))
    (hM : (additiveClosure T).positiveExtRightOrthogonal.{w} M) :
    Module.trace A T M = ⊤ := by
  let p : M ⟶ of A (M ⧸ Module.trace A T M) := ofHom (Module.trace A T M).mkQ
  have hAdd : ∀ {X}, additiveClosure T X → ∀ f : X ⟶ M, f ≫ p = 0 := by
    intro X hX f
    obtain ⟨n, ⟨r⟩⟩ := additiveClosure_iff.1 hX
    have hz : r.r ≫ f ≫ p = 0 := by
      refine biproduct.hom_ext' _ _ fun j ↦ ?_
      rw [comp_zero, ← Category.assoc, ← Category.assoc]
      exact comp_mkQ_trace _
    rw [← r.retract_assoc (f ≫ p), hz, comp_zero]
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

/-- For a module of projective dimension at most one with no self-extensions,
every quotient of a finite power belongs to its positive right Ext orthogonal. -/
theorem positiveExtRightOrthogonal_of_surjective_pi
    (hT : Subsingleton (Ext.{w} T T 1)) (hd : HasProjectiveDimensionLE T 1)
    {n : ℕ} (q : (Fin n → T) →ₗ[A] M) (hq : Function.Surjective q) :
    (additiveClosure T).positiveExtRightOrthogonal.{w} M := by
  let F : Fan (fun _ : Fin n ↦ T) :=
    Fan.mk (of A (Fin n → T)) fun j ↦ ofHom (LinearMap.proj j)
  have hF : IsLimit F := isLimitOfReflects (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A))
    (ModuleCat.productConeIsLimit fun _ : Fin n ↦ T.obj)
  have hP := ((additiveClosure T).extRightOrthogonal.{w} 1).prop_of_isLimit hF
    (fun _ ↦ extRightOrthogonal_additiveClosure_iff.2 hT)
  let p : of A (Fin n → T) ⟶ M := ofHom q
  have : Epi p := ConcreteCategory.epi_of_surjective p hq
  refine positiveExtRightOrthogonal_iff.2 fun i ↦ ?_
  cases i with
  | zero =>
    exact extRightOrthogonal_prop_X₃_of_shortExact (kernelSequence_shortExact p)
      (extRightOrthogonal_additiveClosure_iff.2
        (HasProjectiveDimensionLT.subsingleton T 2 2 le_rfl _)) hP
  | succ i =>
    exact extRightOrthogonal_additiveClosure_iff.2
      (HasProjectiveDimensionLT.subsingleton T 2 _ (by omega) _)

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
    positiveExtRightOrthogonal_of_surjective_pi hT hd q hq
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
      ∃ (n : ℕ) (q : (Fin n → T) →ₗ[A] M), Function.Surjective q :=
  ⟨fun hM ↦ (Module.trace_eq_top_iff_exists_surjective A T M).1
    (trace_eq_top_of_positiveExtRightOrthogonal (isSeparator A) hT.coresolution hM),
    fun ⟨_, q, hq⟩ ↦ positiveExtRightOrthogonal_of_surjective_pi (hT.selfExt 0) hd q hq⟩

end FGModuleCat
