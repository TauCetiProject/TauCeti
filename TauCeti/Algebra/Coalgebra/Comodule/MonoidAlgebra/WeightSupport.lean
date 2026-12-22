/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Descent
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorProduct

/-!
# Weights which occur in a comodule over a monoid algebra

Let `V` be a comodule over the monoid algebra `R[G]`. When `G` is a commutative group, this is a
representation of the diagonalizable group `D(G)`, for example of a split torus. This file studies
two conditions on the weights of `V`.

* `TauCeti.Comodule.HasWeightsIn R G V S`: every weight of `V` lies in the set `S`, that is, the
  weight submodules at the indices outside `S` vanish.
* `TauCeti.Comodule.HasSplitWeight R G V g`: there are a vector `v` of weight `g` and a linear
  functional on `V` with value `1` at `v`. Equivalently, the rank one comodule of weight `g` is a
  direct summand of `V` (`TauCeti.Comodule.hasSplitWeight_iff_exists_hom`).

Over a field, `V` has the split weight `g` as soon as its `g`-weight submodule is nonzero. Over a
general ring this is a stronger condition, and it is stable under base change.

The first condition is inherited by subobjects, quotients, extensions and, when `S` is a submonoid,
by tensor products. So a weight outside `S` cannot be produced from comodules with weights in `S`
by these operations.

## Main results

* `TauCeti.Comodule.HasWeightsIn.of_injective`, `TauCeti.Comodule.HasWeightsIn.of_surjective` and
  `TauCeti.Comodule.HasWeightsIn.of_exact`: subobjects, quotients and extensions.
* `TauCeti.Comodule.HasWeightsIn.tensor`: tensor products, for a submonoid of weights.
* `TauCeti.Comodule.HasSplitWeight.tensor`: split weights multiply in a tensor product.
* `TauCeti.Comodule.HasSplitWeight.monoidAlgebraBaseChange` and
  `TauCeti.Comodule.HasWeightsIn.monoidAlgebraBaseChange`: both conditions are stable under base
  change of the coefficients.
* `TauCeti.Comodule.hasWeightsIn_ofWeights_iff`: the diagonal comodule with weights `wt` has
  weights in `S` exactly when `wt` takes values in `S`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 (representations of diagonalizable
  groups as graded modules).
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R G V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]
  [Comodule R (MonoidAlgebra R G) V]

/-- Every weight of `V` lies in `S`: the weight submodules at the indices outside `S` vanish. -/
def HasWeightsIn (S : Set G) : Prop :=
  ∀ g ∉ S, weightSpace R G V g = ⊥

/-- The weight `g` splits off `V`: some linear functional on `V` takes the value `1` at some vector
of weight `g`. -/
def HasSplitWeight (g : G) : Prop :=
  ∃ v ∈ weightSpace R G V g, ∃ φ : Module.Dual R V, φ v = 1

variable {R G V}
variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

/-! ### Weights in a set -/

/-- Unfolding `HasWeightsIn`. -/
theorem hasWeightsIn_iff {S : Set G} :
    HasWeightsIn R G V S ↔ ∀ g ∉ S, weightSpace R G V g = ⊥ :=
  Iff.rfl

variable (R G V) in
/-- The weights of `V` lie in the set of indices of nonzero weight submodules. -/
theorem hasWeightsIn_setOf_weightSpace_ne_bot :
    HasWeightsIn R G V {g | weightSpace R G V g ≠ ⊥} :=
  fun _ hg ↦ not_not.mp hg

/-- `V` has weights in `S` exactly when `S` contains the indices of all nonzero weight
submodules. -/
theorem hasWeightsIn_iff_subset {S : Set G} :
    HasWeightsIn R G V S ↔ {g | weightSpace R G V g ≠ ⊥} ⊆ S :=
  forall_congr' fun _ ↦ not_imp_comm

/-- Every comodule has weights in the set of all indices. -/
@[simp]
theorem hasWeightsIn_univ : HasWeightsIn R G V Set.univ :=
  fun g hg ↦ absurd (Set.mem_univ g) hg

namespace HasWeightsIn

variable {S T : Set G}

/-- The condition is monotone in the set of weights. -/
theorem mono (h : HasWeightsIn R G V S) (hST : S ⊆ T) : HasWeightsIn R G V T :=
  fun g hg ↦ h g fun hgS ↦ hg (hST hgS)

/-- A nonzero vector of weight `g` puts `g` in `S`. -/
theorem mem_of_ne_zero (h : HasWeightsIn R G V S) {g : G} {v : V} (hv : v ∈ weightSpace R G V g)
    (hv0 : v ≠ 0) : g ∈ S := by
  by_contra hg
  exact hv0 ((Submodule.mem_bot R).mp (h g hg ▸ hv))

/-- A comodule has weights in `S` if comodule morphisms into comodules with weights in `S` detect
its zero vector. -/
theorem of_forall_eq_zero {J : Type*} {W : J → Type*} [∀ j, AddCommMonoid (W j)]
    [∀ j, Module R (W j)] [∀ j, Comodule R (MonoidAlgebra R G) (W j)]
    (f : ∀ j, Hom R (MonoidAlgebra R G) V (W j)) (hf : ∀ v, (∀ j, f j v = 0) → v = 0)
    (h : ∀ j, HasWeightsIn R G (W j) S) : HasWeightsIn R G V S := fun g hg ↦
  (Submodule.eq_bot_iff _).mpr fun v hv ↦ hf v fun j ↦
    (Submodule.mem_bot R).mp (h j g hg ▸ (f j).map_mem_weightSpace hv)

/-- Subobjects of a comodule with weights in `S` have weights in `S`. -/
theorem of_injective (h : HasWeightsIn R G W S) (f : Hom R (MonoidAlgebra R G) V W)
    (hf : Function.Injective f) : HasWeightsIn R G V S :=
  of_forall_eq_zero (J := Unit) (fun _ ↦ f)
    (fun _ hv ↦ hf ((hv ()).trans (map_zero f.toLinearMap).symm)) fun _ ↦ h

/-- Quotients of a comodule with weights in `S` have weights in `S`. -/
theorem of_surjective (h : HasWeightsIn R G V S) (f : Hom R (MonoidAlgebra R G) V W)
    (hf : Function.Surjective f) : HasWeightsIn R G W S := fun g hg ↦ by
  rw [f.weightSpace_eq_map_of_surjective hf, h g hg, Submodule.map_bot]

/-- Extensions of comodules with weights in `S` have weights in `S`: if `V → W → X` is exact and
`V` and `X` have weights in `S`, then so does `W`. -/
theorem of_exact {X : Type*} [AddCommMonoid X] [Module R X] [Comodule R (MonoidAlgebra R G) X]
    (hV : HasWeightsIn R G V S) (hX : HasWeightsIn R G X S)
    {f : Hom R (MonoidAlgebra R G) V W} {p : Hom R (MonoidAlgebra R G) W X}
    (hfp : Function.Exact f p) : HasWeightsIn R G W S := fun g hg ↦ by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := (hfp w).mp ((Submodule.mem_bot R).mp (hX g hg ▸ p.map_mem_weightSpace hw))
  have hv : weightProj R G V g v = 0 :=
    (Submodule.mem_bot R).mp (hV g hg ▸ weightProj_mem_weightSpace g v)
  rw [← weightProj_of_mem hw, ← f.map_weightProj, hv]
  exact map_zero f.toLinearMap

/-- If `V` has weights in a finite set, each vector is the sum of its components at these
weights. -/
theorem sum_weightProj {s : Finset G} (h : HasWeightsIn R G V s) (v : V) :
    ∑ g ∈ s, weightProj R G V g v = v := by
  conv_rhs => rw [← weightDecomposition_sum (R := R) (G := G) v]
  rw [Finsupp.sum_of_support_subset _ (s := s) _ _ fun _ _ ↦ rfl]
  · simp
  · intro g hg
    rw [Finsupp.mem_support_iff, weightDecomposition_apply] at hg
    exact h.mem_of_ne_zero (weightProj_mem_weightSpace g v) hg

end HasWeightsIn

/-- A comodule spanned by a basis of weight vectors with weights in `S` has weights in `S`. -/
theorem _root_.Module.Basis.hasWeightsIn {ι : Type*} {S : Set G} (b : Module.Basis ι R V)
    {wt : ι → G} (hb : ∀ i, b i ∈ weightSpace R G V (wt i)) (h : ∀ i, wt i ∈ S) :
    HasWeightsIn R G V S := fun g hg ↦ by
  rw [b.comoduleWeightSpace_eq_span wt hb g, Set.eq_empty_of_forall_notMem (s := {i | wt i = g})
    fun i hi ↦ hg (hi ▸ h i), Set.image_empty, Submodule.span_empty]

/-! ### Split weights -/

/-- The comodule morphism `v ↦ φ (v_g) • w`, for a linear functional `φ` on `V` and a vector `w`
of weight `g`, where `v_g` is the component of `v` of weight `g`. -/
noncomputable def Hom.ofWeightVector {g : G} (φ : Module.Dual R V) {w : W}
    (hw : w ∈ weightSpace R G W g) : Hom R (MonoidAlgebra R G) V W :=
  .ofMapWeightSpace ((φ ∘ₗ weightProj R G V g).smulRight w) fun h v hv ↦ by
    rw [LinearMap.smulRight_apply, LinearMap.comp_apply]
    obtain rfl | hne := eq_or_ne g h
    · exact Submodule.smul_mem _ _ hw
    · rw [weightProj_of_mem_of_ne hne hv, map_zero, zero_smul]
      exact Submodule.zero_mem _

@[simp]
theorem Hom.ofWeightVector_apply {g : G} (φ : Module.Dual R V) {w : W}
    (hw : w ∈ weightSpace R G W g) (v : V) :
    Hom.ofWeightVector φ hw v = φ (weightProj R G V g v) • w := by
  rw [← Hom.coe_toLinearMap, ofWeightVector, Hom.ofMapWeightSpace_toLinearMap,
    LinearMap.smulRight_apply, LinearMap.comp_apply]

/-- Composing two morphisms `TauCeti.Comodule.Hom.ofWeightVector` through a vector `w` of weight
`g` multiplies by the value of the second functional at `w`. -/
theorem Hom.ofWeightVector_ofWeightVector_apply {X : Type*} [AddCommMonoid X] [Module R X]
    [Comodule R (MonoidAlgebra R G) X] {g : G} (φ : Module.Dual R V) {w : W}
    (hw : w ∈ weightSpace R G W g) (ψ : Module.Dual R W) {x : X} (hx : x ∈ weightSpace R G X g)
    (v : V) : Hom.ofWeightVector ψ hx (Hom.ofWeightVector φ hw v) =
      (φ (weightProj R G V g v) * ψ w) • x := by
  rw [ofWeightVector_apply, ofWeightVector_apply, map_smul, map_smul, weightProj_of_mem hw,
    smul_eq_mul]

/-- Unfolding `HasSplitWeight`. -/
theorem hasSplitWeight_iff {g : G} :
    HasSplitWeight R G V g ↔ ∃ v ∈ weightSpace R G V g, ∃ φ : Module.Dual R V, φ v = 1 :=
  Iff.rfl

/-- The weight of a vector of a basis splits off. -/
theorem _root_.Module.Basis.hasSplitWeight {ι : Type*} (b : Module.Basis ι R V) {i : ι} {g : G}
    (h : b i ∈ weightSpace R G V g) : HasSplitWeight R G V g :=
  ⟨b i, h, b.coord i, by simp⟩

namespace HasSplitWeight

/-- Over a nontrivial semiring, a split weight of `V` lies in every set which contains the weights
of `V`. -/
theorem mem [Nontrivial R] {g : G} {S : Set G} (h : HasSplitWeight R G V g)
    (hS : HasWeightsIn R G V S) : g ∈ S := by
  obtain ⟨v, hv, φ, hφ⟩ := h
  refine hS.mem_of_ne_zero hv ?_
  rintro rfl
  exact zero_ne_one ((map_zero φ).symm.trans hφ)

/-- A split weight of a direct summand of `V` is a split weight of `V`. -/
theorem of_leftInverse {g : G} (h : HasSplitWeight R G W g) (i : Hom R (MonoidAlgebra R G) W V)
    (r : V →ₗ[R] W) (hr : ∀ w, r (i w) = w) : HasSplitWeight R G V g := by
  obtain ⟨w, hw, φ, hφ⟩ := h
  exact ⟨i w, i.map_mem_weightSpace hw, φ ∘ₗ r, by rw [LinearMap.comp_apply, hr, hφ]⟩

end HasSplitWeight

/-- The weight `g` splits off `V` exactly when the rank one comodule `R` of weight `g` is a direct
summand of `V`. -/
theorem hasSplitWeight_iff_exists_hom {g : G} :
    letI : Comodule R (MonoidAlgebra R G) R := ofWeights (Module.Basis.singleton Unit R) fun _ ↦ g
    HasSplitWeight R G V g ↔ ∃ (i : Hom R (MonoidAlgebra R G) R V)
      (r : Hom R (MonoidAlgebra R G) V R), ∀ x, r (i x) = x := by
  let : Comodule R (MonoidAlgebra R G) R := ofWeights (Module.Basis.singleton Unit R) fun _ ↦ g
  have h1 : (1 : R) ∈ weightSpace R G R g := by
    simpa using basis_mem_weightSpace_ofWeights (Module.Basis.singleton Unit R) (fun _ ↦ g) ()
  have hx (x : R) : weightProj R G R g x = x :=
    weightProj_of_mem (by simpa using Submodule.smul_mem _ x h1)
  refine ⟨fun ⟨v, hv, φ, hφ⟩ ↦ ⟨.ofWeightVector LinearMap.id hv, .ofWeightVector φ h1, fun x ↦ ?_⟩,
    fun ⟨i, r, hir⟩ ↦ ⟨i 1, i.map_mem_weightSpace h1, r.toLinearMap, hir 1⟩⟩
  simp [hx, weightProj_of_mem hv, hφ]

/-- Over a field, a weight splits off exactly when its weight submodule is nonzero. The
projectivity hypothesis is automatic over a field; it is needed over a semifield. -/
theorem hasSplitWeight_iff_weightSpace_ne_bot {k V : Type*} [Semifield k] [AddCommMonoid V]
    [Module k V] [Module.Projective k V] [Comodule k (MonoidAlgebra k G) V] {g : G} :
    HasSplitWeight k G V g ↔ weightSpace k G V g ≠ ⊥ := by
  refine ⟨fun h hg ↦ h.mem (S := {g}ᶜ) (fun g' hg' ↦ ?_) rfl, fun h ↦ ?_⟩
  · rwa [Set.notMem_compl_iff.mp hg']
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨v, hv, Module.Projective.exists_dual_eq_one k hv0⟩

/-! ### Tensor products and the trivial comodule -/

section Tensor

variable [Monoid G]

/-- The weight of the trivial comodule `R` is `1`, and it splits off. -/
theorem hasSplitWeight_trivial :
    letI : Comodule R (MonoidAlgebra R G) R := Comodule.trivial
    HasSplitWeight R G R 1 :=
  letI : Comodule R (MonoidAlgebra R G) R := Comodule.trivial
  ⟨1, by simp [MonoidAlgebra.one_def], LinearMap.id, rfl⟩

/-- A trivial comodule has weights in every set which contains `1`. -/
theorem hasWeightsIn_trivial {M : Type*} [AddCommMonoid M] [Module R M] {S : Set G} (hS : 1 ∈ S) :
    letI : Comodule R (MonoidAlgebra R G) M := Comodule.trivial
    HasWeightsIn R G M S := by
  let : Comodule R (MonoidAlgebra R G) M := Comodule.trivial
  intro g hg
  refine (Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_
  have hm1 : m ∈ weightSpace R G M 1 := by simp [MonoidAlgebra.one_def]
  exact (weightProj_of_mem hm).symm.trans (weightProj_of_mem_of_ne (by rintro rfl; exact hg hS) hm1)

attribute [local instance] Comodule.tensor

/-- Comodules with weights in a submonoid are closed under tensor products. -/
theorem HasWeightsIn.tensor {S : Submonoid G} (hV : HasWeightsIn R G V S)
    (hW : HasWeightsIn R G W S) : HasWeightsIn R G (V ⊗[R] W) S := fun g hg ↦ by
  rw [weightSpace_tensor_eq_iSup_mul]
  simp only [iSup_eq_bot]
  rintro h k rfl
  by_cases hh : h ∈ S
  · rw [hW k fun hk ↦ hg (S.mul_mem hh hk), Submodule.map₂_bot_right]
  · rw [hV h hh, Submodule.map₂_bot_left]

/-- Split weights multiply in a tensor product. -/
theorem HasSplitWeight.tensor {g h : G} (hV : HasSplitWeight R G V g)
    (hW : HasSplitWeight R G W h) : HasSplitWeight R G (V ⊗[R] W) (g * h) := by
  obtain ⟨v, hv, φ, hφ⟩ := hV
  obtain ⟨w, hw, ψ, hψ⟩ := hW
  exact ⟨v ⊗ₜ w, tmul_mem_weightSpace_tensor hv hw,
    LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ, by simp [hφ, hψ]⟩

end Tensor

/-! ### Diagonal comodules -/

section OfWeights

variable {M ι : Type*} [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (wt : ι → G)

/-- The weights of a diagonal comodule split off. -/
theorem hasSplitWeight_ofWeights (i : ι) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    HasSplitWeight R G M (wt i) :=
  letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  b.hasSplitWeight (basis_mem_weightSpace_ofWeights b wt i)

/-- Over a nontrivial semiring, a diagonal comodule has weights in `S` exactly when its weight
function takes values in `S`. -/
theorem hasWeightsIn_ofWeights_iff [Nontrivial R] {S : Set G} :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    HasWeightsIn R G M S ↔ ∀ i, wt i ∈ S :=
  letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  ⟨fun h i ↦ (hasSplitWeight_ofWeights b wt i).mem h,
    b.hasWeightsIn (basis_mem_weightSpace_ofWeights b wt)⟩

end OfWeights

/-! ### Base change -/

section BaseChange

variable {G : Type*} [CommMonoid G]

/-- **Split weights are stable under base change of the coefficients.** -/
theorem HasSplitWeight.monoidAlgebraBaseChange [Comodule R (MonoidAlgebra R G) V] (A : Type*)
    [CommSemiring A] [Algebra R A] {g : G} (h : HasSplitWeight R G V g) :
    letI := monoidAlgebraBaseChange A ‹Comodule R (MonoidAlgebra R G) V›
    HasSplitWeight A G (A ⊗[R] V) g := by
  obtain ⟨v, hv, φ, hφ⟩ := h
  exact ⟨1 ⊗ₜ v, tmul_mem_weightSpace_monoidAlgebraBaseChange _ 1 hv, Module.Dual.baseChange A φ,
    by simp [hφ]⟩

/-- Base change of the coefficients does not introduce new weights. -/
theorem HasWeightsIn.monoidAlgebraBaseChange {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Comodule R (MonoidAlgebra R G) V] (A : Type*) [CommRing A] [Algebra R A]
    {S : Set G} (h : HasWeightsIn R G V S) :
    letI := monoidAlgebraBaseChange A ‹Comodule R (MonoidAlgebra R G) V›
    HasWeightsIn A G (A ⊗[R] V) S := fun g hg ↦ by
  rw [weightSpace_monoidAlgebraBaseChange, h g hg, Submodule.baseChange_bot]

end BaseChange

end TauCeti.Comodule
