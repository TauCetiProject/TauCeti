/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
-- Non-public: the semisimplicity of base change for modules over an algebra, and the action of
-- `L ⊗[k] B` on `L ⊗[k] V`, are used only inside the proof.
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.RepresentationTheory.Semisimple.Range
import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RingTheory.Semisimple.BaseChange
import TauCeti.RingTheory.SimpleModule.Basic
-- Non-public: absolute irreducibility and its invariance under base change, and the splitting of a
-- representation along complementary subrepresentations or equivariant projections, are used only
-- inside the proofs.
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.RankOne
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimple representations under base change

Let `k` be a perfect field and `ρ` a finite-dimensional semisimple representation of a monoid `G`
over `k`. Then for every field extension `L / k` the base change `L ⊗[k] ρ` is semisimple
(`Representation.isSemisimpleRepresentation_baseChange`). The continuous version is in
`TauCeti.RepresentationTheory.Continuous.BaseChangeSemisimple`.

The proof applies `TauCeti.isSemisimpleModule_tensorProduct_of_perfectField` to the image `B` of
`k[G]` in `End_k(V)`, with `V` as a `B`-module: `L ⊗[k] V` is a semisimple module over `L ⊗[k] B`,
and `L[G]` acts on it through a surjection onto `L ⊗[k] B`.

This fails for imperfect `k`: for `k = 𝔽_p(s)`, `L = k(s^{1/p})` and `G = Lˣ` acting on `V = L`
by multiplication, `V` is simple, but `L ⊗[k] V` is the regular module of the non-reduced ring
`L ⊗[k] L`, which is not semisimple.

Over an arbitrary field `k`, a semisimple representation on a plane in which some operator `ρ g`
has an eigenvalue in `k` without being a scalar also stays semisimple under every base change
(`Representation.isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two`). Such
a plane is either a sum of two lines or absolutely irreducible. This applies to a two-dimensional
Galois representation over a field of characteristic other than `2` in which a complex
conjugation acts with trace `0`. More generally, over any field, a semisimple representation whose
irreducible subrepresentations are absolutely irreducible stays semisimple under every base change
(`Representation.isSemisimpleRepresentation_baseChange_of_forall_isAtom`): it is spanned by the
images of the base changes of those subrepresentations, which are irreducible.

Conversely, semisimplicity descends: if `L ⊗[k] ρ` is semisimple for some field `L` over `k`, then
`ρ` is semisimple, over any field and in any dimension
(`Representation.isSemisimpleRepresentation_of_baseChange`). An equivariant projection of
`L ⊗[k] V` onto `L ⊗[k] S`, followed by a `k`-linear functional `L → k` taking `1` to `1`, is an
equivariant projection of `V` onto `S`.
-/

public section

open scoped TensorProduct MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (L : Type*) [Field L] [Algebra k L]

/-- The `k`-algebra map `L[G] → L ⊗[k] B` sending `c • g` to `c ⊗ ψ g`, for a `k`-algebra map
`ψ : k[G] → B`: the identification `L[G] ≃ k[G] ⊗[k] L ≃ L ⊗[k] k[G]` followed by the tensor map
of `ψ`. -/
private noncomputable abbrev liftBaseChange {B : Type*} [Ring B] [Algebra k B]
    (ψ : k[G] →ₐ[k] B) : L[G] →ₐ[k] L ⊗[k] B :=
  (Algebra.TensorProduct.map (AlgHom.id k L) ψ).comp
    ((Algebra.TensorProduct.comm k k[G] L).toAlgHom.comp
      (MonoidAlgebra.tensorAlgEquiv k L G).symm.toAlgHom)

/-- `r ∈ L[G]` acts on `L ⊗[k] V` through `L ⊗[k] B`, for `B` the image of `k[G]` in `End_k(V)`,
as it does through the base-changed representation. -/
private theorem tensorPairAction_liftBaseChange_apply (ρ : Representation k G V) (r : L[G])
    (x : L ⊗[k] V) :
    TauCeti.BialgebraModule.tensorPairAction k L V (A := L) (B := ρ.asAlgebraHom.range)
      (liftBaseChange L ρ.asAlgebraHom.rangeRestrict r) x =
      (ρ.baseChange L).asAlgebraHom r x := by
  induction r using MonoidAlgebra.induction_linear generalizing x with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g c =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul l v => simp [Subalgebra.smul_def, TensorProduct.smul_tmul']

/-- **Semisimplicity is preserved by base change over a perfect field.** A finite-dimensional
semisimple representation of a monoid over a perfect field `k` remains semisimple after extending
scalars to any field extension `L / k`. -/
instance isSemisimpleRepresentation_baseChange [PerfectField k] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    (ρ.baseChange L).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  set ψ := ρ.asAlgebraHom.rangeRestrict
  have := ρ.isSemisimpleModule_range_asAlgebraHom
  let act := TauCeti.BialgebraModule.tensorPairAction k L V (A := L) (B := ρ.asAlgebraHom.range)
  let : Module (L ⊗[k] ρ.asAlgebraHom.range) (L ⊗[k] V) := Module.compHom _ act.toRingHom
  have hss := TauCeti.isSemisimpleModule_tensorProduct_of_perfectField (k := k)
    (A := ρ.asAlgebraHom.range) (M := V) L fun l l' a m ↦ by
      -- The action on `L ⊗[k] V` is `act` through `Module.compHom`.
      change act (l ⊗ₜ a) (l' ⊗ₜ m) = _
      simp [act]
  let : Module (L ⊗[k] ρ.asAlgebraHom.range) (ρ.baseChange L).asModule :=
    (inferInstance : Module (L ⊗[k] ρ.asAlgebraHom.range) (L ⊗[k] V))
  exact (RingHom.isSemisimpleModule_iff_of_surjective (M := (ρ.baseChange L).asModule)
    (liftBaseChange L ψ).toRingHom
    ((Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
      (AlgHom.rangeRestrict_surjective _)).comp
        ((Algebra.TensorProduct.comm k k[G] L).surjective.comp
          (MonoidAlgebra.tensorAlgEquiv k L G).symm.surjective))
    fun r x ↦ tensorPairAction_liftBaseChange_apply L ρ r x).mpr hss

/-- **Semisimplicity of a plane survives base change in the presence of a nonscalar operator with
an eigenvalue.** Let `ρ` be a semisimple representation of a monoid over any field `k` on a plane,
and suppose some operator `ρ g` has an eigenvalue `a ∈ k` without being the scalar `a`. Then the
extension of scalars of `ρ` to every field `L` is semisimple; `k` need not be perfect.

The operator `ρ g` cannot be dropped: for `k = 𝔽₂(s)`, the field `k(√s)`, on which its group of
units acts by multiplication, is an irreducible plane over `k`, while its extension of scalars to
`k(√s)` is the regular module of the non-reduced ring `k(√s) ⊗[k] k(√s)`. -/
theorem isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] (hdim : Module.finrank k V = 2)
    {g : G} {a : k} (ha : Module.End.HasEigenvalue (ρ g) a)
    (hne : ρ g ≠ algebraMap k (Module.End k V) a) :
    (ρ.baseChange L).IsSemisimpleRepresentation := by
  -- An irreducible `ρ` is absolutely irreducible, and stays so after extension of scalars.
  by_cases hρ : ρ.IsIrreducible
  · have := (isAbsolutelyIrreducible_baseChange_iff (K := L).mpr
      (isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two hρ hdim ha hne)).isIrreducible
    infer_instance
  -- Otherwise `ρ` is the sum of a proper nonzero subrepresentation `W` and a complement `W'`.
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨W, hWbot, hWtop⟩ : ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! h
    exact hρ ⟨fun W ↦ (eq_or_ne W ⊥).imp_right (h W)⟩
  obtain ⟨W', hWW'⟩ := exists_isCompl W
  have hW'bot : W' ≠ ⊥ := fun h ↦ hWtop (by simpa [h] using hWW'.sup_eq_top)
  -- Both are lines, so their extensions of scalars are lines, hence irreducible.
  have hsum := Submodule.finrank_add_eq_of_isCompl (Subrepresentation.isCompl_toSubmodule.mpr hWW')
  have hpos (U : Subrepresentation ρ) (hU : U ≠ ⊥) : 0 < Module.finrank k U.toSubmodule :=
    Submodule.one_le_finrank_iff.mpr fun h ↦ hU (Subrepresentation.toSubmodule_injective
      (h.trans Subrepresentation.toSubmodule_bot.symm))
  have h₁ := hpos W hWbot
  have h₂ := hpos W' hW'bot
  have := isIrreducible_of_finrank_eq_one (W.toRepresentation.baseChange L)
    (by rw [Module.finrank_baseChange]; omega)
  have := isIrreducible_of_finrank_eq_one (W'.toRepresentation.baseChange L)
    (by rw [Module.finrank_baseChange]; omega)
  exact (((Subrepresentation.equivProdOfIsCompl hWW').baseChange L).trans
    (baseChangeProdEquiv _ _)).isSemisimpleRepresentation_iff.mpr inferInstance

/-- **Semisimplicity survives base change when the irreducible subrepresentations are absolutely
irreducible.** If `ρ` is semisimple over any field `k` and each of its irreducible
subrepresentations is absolutely irreducible, then `L ⊗[k] ρ` is semisimple for every field `L`
over `k`; neither perfectness of `k` nor finite dimension is needed. -/
theorem isSemisimpleRepresentation_baseChange_of_forall_isAtom (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation]
    (h : ∀ S : Subrepresentation ρ, IsAtom S → IsAbsolutelyIrreducible S.toRepresentation) :
    (ρ.baseChange L).IsSemisimpleRepresentation := by
  -- `L ⊗[k] ρ` is spanned by the images of the irreducible `L ⊗[k] S`, for the atoms `S` of `ρ`.
  let f (S : {S : Subrepresentation ρ // IsAtom S}) :
      IntertwiningMap ((S : Subrepresentation ρ).toRepresentation.baseChange L)
        (ρ.baseChange L) :=
    (S : Subrepresentation ρ).subtype.baseChange L
  refine isSemisimpleRepresentation_of_iSup_eq_top (σ := fun S ↦ (f S).range) (fun S ↦ ?_) ?_
  · have := (isAbsolutelyIrreducible_baseChange_iff (K := L) |>.mpr (h S S.property)).isIrreducible
    exact (f S).isSemisimpleRepresentation_range
  have hV := (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).mp ‹_›
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul a v =>
    have hv : v ∈ ⨆ S : {S : Subrepresentation ρ // IsAtom S},
        (S : Subrepresentation ρ).toSubmodule := hV ▸ Submodule.mem_top
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ a ?_
    refine Submodule.iSup_induction _ (motive := fun v ↦ (1 : L) ⊗ₜ[k] v ∈ _) hv
      (fun S v hv ↦ Submodule.mem_iSup_of_mem S ⟨1 ⊗ₜ ⟨v, hv⟩, by simp [f]⟩) (by simp)
      fun v w hv hw ↦ ?_
    simpa [TensorProduct.tmul_add] using add_mem hv hw

/-- **Semisimplicity descends along field extensions.** If the extension of scalars of `ρ` to a
field `L` is semisimple, then `ρ` is semisimple, over any field `k` and in any dimension. -/
theorem isSemisimpleRepresentation_of_baseChange (ρ : Representation k G V)
    [(ρ.baseChange L).IsSemisimpleRepresentation] : ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_forall_exists_equivariant_projection]
  intro S
  -- An equivariant projection `Q` of `L ⊗[k] V` onto `L ⊗[k] S`, followed by a functional
  -- `l : L → k` with `l 1 = 1` on the first factor, is an equivariant projection onto `S`.
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : L) ≠ 0)
  let π : L ⊗[k] V →ₗ[k] V := _root_.TensorProduct.lid k V ∘ₗ LinearMap.rTensor V l
  have hπ (a : L) (v : V) : π (a ⊗ₜ v) = l a • v := by simp [π]
  have hπG (g : G) (x : L ⊗[k] V) : π (ρ.baseChange L g x) = ρ g (π x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [hπ]
    | add x y hx hy => simp only [map_add, hx, hy]
  let R := (S.subtype.baseChange L).range
  obtain ⟨Q, hQid, hQG⟩ := Subrepresentation.exists_equivariant_projection R
  let P : V →ₗ[k] V := π ∘ₗ (R.toSubmodule.subtype.restrictScalars k) ∘ₗ (Q.restrictScalars k) ∘ₗ
    TensorProduct.mk k L V 1
  have hP (v : V) : P v = π (Q (1 ⊗ₜ v)) := rfl
  have hπS (y : L ⊗[k] S.toSubmodule) : π (S.subtype.baseChange L y) ∈ S.toSubmodule := by
    induction y using TensorProduct.inductionOn with
    | tmul a s => simpa [hπ] using S.toSubmodule.smul_mem (l a) s.property
    | add y z hy hz => simpa using S.toSubmodule.add_mem hy hz
  have hmem (v : V) : P v ∈ S.toSubmodule := by
    obtain ⟨y, hy⟩ := (Q (1 ⊗ₜ v)).property
    rw [hP, ← hy]
    exact hπS y
  refine ⟨P.codRestrict S.toSubmodule hmem, fun x ↦ Subtype.ext ?_, fun g v ↦ ?_⟩
  · have hx : (Q (1 ⊗ₜ (x : V)) : L ⊗[k] V) = 1 ⊗ₜ (x : V) :=
      congrArg Subtype.val (hQid ⟨1 ⊗ₜ (x : V), 1 ⊗ₜ x, by simp⟩)
    simp [hP, hx, hπ, hl]
  · have h1 : (1 : L) ⊗ₜ[k] ρ g v = ρ.baseChange L g (1 ⊗ₜ v) := by simp
    simp only [LinearMap.codRestrict_apply, hP, h1, hQG, hπG]

end Representation
