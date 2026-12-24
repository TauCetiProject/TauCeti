/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.GenericFiber
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The generic fibre of a standard symplectic lattice chain

Let `R` be a commutative ring with an element `π`, let `a` be the sequence of indices of a standard
lattice chain, and let `Q` be the antidiagonal alternating form on `R^(2m)` (`TauCeti.JAntidiag`).
As in `TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic`, `Λ_j` stands for a copy of the
free module `R^(2m)`, with the diagonal coordinate map to `Λ_0 = R^(2m)`
(`TauCeti.AlgebraicGeometry.standardLatticeInclusion`). The pullback of `Q` along this map is an
alternating form `TauCeti.AlgebraicGeometry.standardLatticeForm R π m j` on `R^(2m)`. It is `Q`
itself for `j = 0`, and it becomes perfect wherever `π` is invertible. If `π` is a nonzerodivisor,
for example a uniformizer of a discrete valuation ring, then `Λ_j` is a lattice in `R[1/π]^(2m)`,
the coordinate map is its inclusion in `Λ_0`, and the pullback is the restriction of `Q` to `Λ_j`,
read in its standard basis. The *isotropic Grassmannian* of `Λ_j`
(`TauCeti.AlgebraicGeometry.standardIsotropicGrassmannian`) is the closed subscheme of the
Grassmannian of `R^(2m)` of quotient rank `m` over which this form vanishes on the tautological
submodule. Where `π` is invertible, it is the Lagrangian Grassmannian: its points are their own
orthogonals (`TauCeti.AlgebraicGeometry.toSubmodule_eq_orthogonal_standardLatticeForm_of_le`).

Suppose that the chain is strictly increasing and that `a j = -a 0` for some `j`, that is, for a
nonzerodivisor `π`, that the periodic chain contains the dual lattice of its first lattice. Then the
first summand of every point of the symplectic incidence scheme is isotropic for the pulled-back
form, even where `π` is not invertible, so the projection to the first lattice maps the symplectic
incidence scheme to the isotropic Grassmannian of `Λ_{a 0}`
(`TauCeti.AlgebraicGeometry.standardSymplecticChainProjection`). This file proves that the
projection becomes an isomorphism after every base change that inverts `π`. Over a discrete
valuation ring with uniformizer `π` this identifies the generic fibre of the symplectic local model
with the Lagrangian Grassmannian of the symplectic space.

The proof compares pairings. For `j ≠ 0`, the pullback of `Q` along the coordinate maps of `Λ_j` and
`Λ_{2m - j}` is `π` times `Q`
(`TauCeti.AlgebraicGeometry.compl₁₂_standardLatticeInclusion_neg`). For a nonzerodivisor `π` this
says that inside `R[1/π]^(2m)` the form `Q` pairs `Λ_j` with `Λ_{2m - j}` to `π` times the perfect
pairing of `Λ_j` with its dual lattice `Λ_{-j} = π⁻¹ Λ_{2m - j}`. Where `π` is invertible all
summands of a point have the same image in the base change of `Λ_0`, and every annihilator condition
says that this image is isotropic for `Q`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardLatticeForm R π m j`: the pullback of the antidiagonal form
  along the coordinate map from `Λ_j` to `Λ_0`.
* `TauCeti.AlgebraicGeometry.standardIsotropicGrassmannian R π m j`: the points of the
  Grassmannian of `Λ_j` of quotient rank `m` that are isotropic for this form.
* `TauCeti.AlgebraicGeometry.standardSymplecticChainProjection`: the projection of the symplectic
  incidence scheme to the isotropic Grassmannian of the first lattice.

## Main results

* `TauCeti.AlgebraicGeometry.isPerfPair_baseChange_standardLatticeForm`: the pulled-back form is a
  perfect pairing wherever `π` is invertible.
* `TauCeti.AlgebraicGeometry.toSubmodule_eq_orthogonal_standardLatticeForm_of_le`: wherever `π` is
  invertible, the points of this Grassmannian are their own orthogonals.
* `TauCeti.AlgebraicGeometry.standardSymplecticChain_le_orthogonal`: the first summand of a point
  of the symplectic incidence scheme is isotropic for the pulled-back form, over every algebra.
* `TauCeti.AlgebraicGeometry.isIso_pullback_map_standardSymplecticChainProjection`: the projection
  becomes an isomorphism after every base change that inverts `π`.

## References

* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the standard self-dual lattice chains and the generic fibre of the symplectic local models.
* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {π : R} {m : ℕ}

/-! ### The pullback of the symplectic form to a standard lattice -/

section Form

variable (R π m) in
/-- The pullback of the antidiagonal alternating form `Q` along the diagonal coordinate map
`standardLatticeInclusion R π j` from `Λ_j` to `Λ_0`. If `π` is a nonzerodivisor, it is the
restriction of `Q` to the standard lattice `Λ_j = π R e₀ ⊕ ⋯ ⊕ π R e_{j-1} ⊕ R e_j ⊕ ⋯`, in the
standard basis `π e₀, …, π e_{j-1}, e_j, …`. -/
noncomputable def standardLatticeForm (j : Fin (m + m)) :
    LinearMap.BilinForm R (Fin (m + m) → R) :=
  (toBilin' (JAntidiag m R)).compl₁₂ (standardLatticeInclusion R π j)
    (standardLatticeInclusion R π j)

@[simp]
theorem standardLatticeForm_apply (j : Fin (m + m)) (x y : Fin (m + m) → R) :
    standardLatticeForm R π m j x y =
      toBilin' (JAntidiag m R) (standardLatticeInclusion R π j x)
        (standardLatticeInclusion R π j y) :=
  (rfl)

/-- The base change of `standardLatticeForm` is the pullback of the base change of the antidiagonal
form along the base change of the coordinate map from `Λ_j` to `Λ_0`. -/
theorem baseChange_standardLatticeForm (A : Type*) [CommRing A] [Algebra R A]
    (j : Fin (m + m)) :
    (standardLatticeForm R π m j).baseChange A =
      ((toBilin' (JAntidiag m R)).baseChange A).compl₁₂
        ((standardLatticeInclusion R π j).baseChange A)
        ((standardLatticeInclusion R π j).baseChange A) :=
  LinearMap.BilinForm.baseChange_compl₁₂ _ _ _

/-- The pullback to `Λ_0` is the antidiagonal form itself. -/
theorem standardLatticeForm_of_val_eq_zero {j : Fin (m + m)} (hj : j.val = 0) :
    standardLatticeForm R π m j = toBilin' (JAntidiag m R) := by
  rw [standardLatticeForm, standardLatticeInclusion_of_val_eq_zero π hj, LinearMap.compl₁₂_id_id]

/-- The pullback of the antidiagonal form to a standard lattice is alternating. -/
theorem isAlt_standardLatticeForm (j : Fin (m + m)) : (standardLatticeForm R π m j).IsAlt :=
  fun x ↦ by rw [standardLatticeForm_apply, isAlt_toBilin'_JAntidiag R]

/-- **The pulled-back form is generically perfect.** Where the period parameter is invertible, the
pullback of the antidiagonal form to a standard lattice is a perfect pairing. -/
theorem isPerfPair_baseChange_standardLatticeForm {A : Type u} [CommRing A] [Algebra R A]
    (hπ : IsUnit (algebraMap R A π)) (j : Fin (m + m)) :
    ((standardLatticeForm R π m j).baseChange A).IsPerfPair := by
  let e := LinearEquiv.ofBijective _ (baseChange_standardLatticeInclusion_bijective π hπ j)
  refine LinearMap.IsPerfPair.congr ((toBilin' (JAntidiag m R)).baseChange A) e e _ ?_
  rw [baseChange_standardLatticeForm]
  ext x y
  simp [e]

/-- **Isotropic points are generically Lagrangian.** Where the period parameter is invertible, a
point of the Grassmannian of `R^(2m)` of quotient rank `m` that is isotropic for the pullback of
the antidiagonal form to `Λ_j` is its own orthogonal. -/
theorem toSubmodule_eq_orthogonal_standardLatticeForm_of_le {A : Type u} [CommRing A] [Algebra R A]
    (hπ : IsUnit (algebraMap R A π)) {j : Fin (m + m)} {N : G(m, A ⊗[R] (Fin (m + m) → R); A)}
    (hN : N.toSubmodule ≤
      ((standardLatticeForm R π m j).baseChange A).orthogonal N.toSubmodule) :
    N.toSubmodule = ((standardLatticeForm R π m j).baseChange A).orthogonal N.toSubmodule := by
  have := isPerfPair_baseChange_standardLatticeForm hπ j
  exact (le_orthogonal_iff_eq (fun p ↦ (Module.rankAtStalk_baseChange p).trans
    (Module.rankAtStalk_fin_fun _ _)) _ N).mp hN

/-- **The pairing of a lattice with its dual.** For `j ≠ 0`, the pullback of the antidiagonal form
along the coordinate maps from `Λ_j` and `Λ_{2m - j}` to `Λ_0` is `π` times the antidiagonal form.
For `j = 0` no factor appears. If `π` is a nonzerodivisor, this says that the antidiagonal form
restricts on `Λ_j × Λ_{2m - j}` to `π` times the perfect pairing of `Λ_j` with its dual lattice
`Λ_{-j} = π⁻¹ Λ_{2m - j}`, whose Gram matrix in the standard bases is the antidiagonal one, while
`Λ_0` is self-dual. -/
theorem compl₁₂_standardLatticeInclusion_neg (j : Fin (m + m)) :
    (toBilin' (JAntidiag m R)).compl₁₂ (standardLatticeInclusion R π j)
        (standardLatticeInclusion R π (-j)) =
      (if j.val = 0 then 1 else π) • toBilin' (JAntidiag m R) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  have hj := Fin.val_neg' j
  simp only [LinearMap.compl₁₂_apply, standardLatticeInclusion_apply]
  rw [toBilin'_JAntidiag_mul_mul (c' := (if j.val = 0 then 1 else π) • 1) (d' := 1) fun k ↦ ?_]
  · simp only [smul_mul_assoc, one_mul, map_smul, LinearMap.smul_apply]
  -- for `j ≠ 0`, exactly one of `k < j` and `2m - 1 - k < 2m - j` holds
  simp only [Fin.lt_def, Fin.val_rev, hj, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have := j.isLt
  rcases Nat.eq_zero_or_pos j.val with h | h
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]
    grind

/-- **The pulled-back form through the dual lattice.** Suppose that `a 0 ≠ 0`, that `a j = -a 0`,
and that `a 0 ≤ a j`, which is automatic for a monotone chain. Then the pullback of the antidiagonal
form to `Λ_{a 0}` pairs `x` with `y` to the antidiagonal pairing of `x` with the image of `y` under
the coordinate map `standardChainPeriodInclusion R π a j`. If `π` is a nonzerodivisor, the
condition on `j` says that `Λ_{a 0}^∨ = π⁻¹ Λ_{a j}`, and the image of `y` is the coordinate vector
of `π y` in the standard basis of `Λ_{a j}`. -/
theorem standardLatticeForm_eq_compl₁₂_standardChainPeriodInclusion {r : ℕ}
    {a : Fin (r + 1) → Fin (m + m)} {j : Fin (r + 1)} (h₀ : (a 0).val ≠ 0) (ha : a 0 ≤ a j)
    (hj : a j = -a 0) :
    standardLatticeForm R π m (a 0) =
      (toBilin' (JAntidiag m R)).compl₁₂ LinearMap.id (standardChainPeriodInclusion R π a j) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  have hj' : (a j).val = m + m - (a 0).val := by
    rw [hj, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  simp only [standardLatticeForm_apply, LinearMap.compl₁₂_apply, standardLatticeInclusion_apply,
    standardChainPeriodInclusion_apply, LinearMap.id_apply]
  rw [toBilin'_JAntidiag_mul_mul (c' := 1) (d' := fun k ↦ if a 0 ≤ k ∧ k < a j then 1 else π)
    fun k ↦ ?_, one_mul]
  -- `k < a 0` and `2m - 1 - k < a 0` do not both hold, because `a 0 ≤ m`
  simp only [Fin.lt_def, Fin.le_def, Fin.val_rev, Pi.one_apply, one_mul] at ha ⊢
  grind

end Form

/-! ### The projection to the isotropic Grassmannian of the first lattice -/

variable (R π m) in
/-- The **isotropic Grassmannian** of the standard lattice `Λ_j`: the closed subscheme of the
Grassmannian of `R^(2m)` of quotient rank `m` over which the tautological submodule is isotropic
for the pullback `TauCeti.AlgebraicGeometry.standardLatticeForm R π m j` of the antidiagonal
form. Where `π` is invertible, the isotropic submodules of quotient rank `m` are Lagrangian
(`TauCeti.AlgebraicGeometry.toSubmodule_eq_orthogonal_standardLatticeForm_of_le`). -/
noncomputable abbrev standardIsotropicGrassmannian (j : Fin (m + m)) : Over (Spec (.of R)) :=
  Over.mk ((schemeIsotropicLocus m (standardLatticeForm R π m j)).subschemeι ≫
    toSpec R (Fin (m + m) → R) m)

variable {r : ℕ} {a : Fin (r + 1) → Fin (m + m)} {A : Type u} [CommRing A] [Algebra R A]

/-- **The first summand is isotropic for the pulled-back form.** Suppose that the chain is strictly
increasing and contains the dual of its first lattice, in the sense that `a j = -a 0` for some `j`.
For an affine point of the symplectic incidence scheme over any algebra `A`, the summand of the
first lattice `Λ_{a 0}` is isotropic for the pullback of the antidiagonal form to `Λ_{a 0}`. -/
theorem standardSymplecticChain_le_orthogonal (ha : StrictMono a) (hdual : ∃ j, a j = -a 0)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) :
    ((pairingSchemeHomEquiv g).val 0).toSubmodule ≤
      ((standardLatticeForm R π m (a 0)).baseChange A).orthogonal
        ((pairingSchemeHomEquiv g).val 0).toSubmodule := by
  obtain ⟨j, hj⟩ := hdual
  obtain ⟨htrans, hpair⟩ := (pairingSchemeHomEquiv g).property
  intro y hy
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  by_cases h₀ : (a 0).val = 0
  · -- the first lattice is `Λ_0`, which is self-dual
    rw [standardLatticeForm_of_val_eq_zero h₀]
    refine hpair ⟨(0, 0), Fin.ext ?_⟩ x hx y hy
    simp [Fin.val_neg', h₀]
  · -- the coordinate map from the next period maps the first summand to that of the dual lattice
    rw [standardLatticeForm_eq_compl₁₂_standardChainPeriodInclusion h₀
      (ha.monotone (Fin.zero_le j)) hj]
    simp only [LinearMap.BilinForm.baseChange_compl₁₂, LinearMap.compl₁₂_apply,
      LinearMap.baseChange_id, LinearMap.id_apply]
    exact hpair ⟨(0, j), hj⟩ x hx _ <| map_standardChainPeriodInclusion_le π ha
      (N := fun i ↦ ((pairingSchemeHomEquiv g).val i).toSubmodule) htrans j
      (Submodule.mem_map_of_mem hy)

/-- **Isotropy of one submodule implies every annihilator condition.** Where the period parameter is
invertible, if the first submodule of a family compatible with the transitions is isotropic for the
pullback of the antidiagonal form to the first lattice, then the submodules at indices `i` and `j`
with `a j = -a i` are orthogonal. -/
theorem standardChain_toBilin'_JAntidiag_apply_eq_zero_of_le_orthogonal
    (hπ : IsUnit (algebraMap R A π))
    {N : Fin (r + 1) → Submodule A (A ⊗[R] (Fin (m + m) → R))}
    (hN : ∀ i, (N (finRotate _ i)).map ((standardChainTransition R π a i).baseChange A) ≤ N i)
    (h₀ : N 0 ≤ ((standardLatticeForm R π m (a 0)).baseChange A).orthogonal (N 0))
    {i j : Fin (r + 1)} (hij : a j = -a i) {x y : A ⊗[R] (Fin (m + m) → R)}
    (hx : x ∈ N i) (hy : y ∈ N j) :
    (toBilin' (JAntidiag m R)).baseChange A x y = 0 := by
  have himage := (standardChain_compatible_iff_map_standardLatticeInclusion π a hπ N).mp hN
  -- the images of `x` and `y` in the base change of `Λ_0` come from the first submodule
  obtain ⟨x₀, hx₀, hx'⟩ := (himage i).le (Submodule.mem_map_of_mem hx)
  obtain ⟨y₀, hy₀, hy'⟩ := (himage j).le (Submodule.mem_map_of_mem hy)
  have h : ((standardLatticeForm R π m (a 0)).baseChange A) x₀ y₀ = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp (h₀ hy₀) x₀ hx₀
  rw [baseChange_standardLatticeForm, LinearMap.compl₁₂_apply, hx', hy', hij] at h
  -- on these images, the form is a unit times its value on `x` and `y`
  have hpair := congrArg (fun B : LinearMap.BilinForm R _ ↦ B.baseChange A x y)
    (compl₁₂_standardLatticeInclusion_neg (R := R) (π := π) (a i))
  simp only [LinearMap.BilinForm.baseChange_compl₁₂, LinearMap.BilinForm.baseChange_smul,
    LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul, h] at hpair
  refine (IsUnit.mul_right_eq_zero ?_).mp hpair.symm
  split_ifs <;> simp [hπ]

/-- The factorization of the projection to the first lattice through the isotropic Grassmannian,
determined by its values on affine points. -/
private noncomputable def firstSummandLift (ha : StrictMono a) (hdual : ∃ j, a j = -a 0) :
    (standardSymplecticChainScheme R π m a).left ⟶
      (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subscheme :=
  Scheme.homOfAffinePointsOver (standardSymplecticChainScheme R π m a).hom
    (fun _ _ _ g hg ↦ (schemeIsotropicLocusHomEquiv m (standardLatticeForm R π m (a 0)) _
      ⟨_, standardSymplecticChain_le_orthogonal ha hdual (Over.homMk g hg)⟩).val)
    fun _ _ _ _ _ _ _ _ _ _ ↦ by
      rw [← cancel_mono (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subschemeι,
        Category.assoc, schemeIsotropicLocusHomEquiv_apply_comp_subschemeι,
        schemeIsotropicLocusHomEquiv_apply_comp_subschemeι,
        toSchemeHom_pairingSchemeHomEquiv_apply, toSchemeHom_pairingSchemeHomEquiv_apply]
      simp only [Over.homMk_left, Category.assoc]

private theorem firstSummandLift_subschemeι (ha : StrictMono a) (hdual : ∃ j, a j = -a 0) :
    firstSummandLift (R := R) (π := π) ha hdual ≫
        (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subschemeι =
      pairingSchemeπ R _ _ _ _ _ _ _ _ 0 :=
  Scheme.hom_ext_of_forall_spec_over (standardSymplecticChainScheme R π m a).hom
    fun _ _ _ g hg ↦ by
      rw [firstSummandLift, Scheme.comp_homOfAffinePointsOver_assoc _ _ _ g hg,
        schemeIsotropicLocusHomEquiv_apply_comp_subschemeι,
        toSchemeHom_pairingSchemeHomEquiv_apply]
      simp only [Over.homMk_left]

/-- **The projection to the first lattice.** For a strictly increasing chain containing the dual of
its first lattice, the projection of the symplectic incidence scheme to the Grassmannian of the
first lattice `Λ_{a 0}` factors through the isotropic Grassmannian of `Λ_{a 0}`. This is a
morphism over the base ring, defined without inverting `π`. -/
noncomputable def standardSymplecticChainProjection (ha : StrictMono a)
    (hdual : ∃ j, a j = -a 0) :
    standardSymplecticChainScheme R π m a ⟶ standardIsotropicGrassmannian R π m (a 0) :=
  Over.homMk (firstSummandLift ha hdual) <| (Category.assoc _ _ _).symm.trans <| by
    rw [firstSummandLift_subschemeι, pairingSchemeπ_toSpec]

/-- The projection to the isotropic Grassmannian, followed by the inclusion into the Grassmannian,
is the projection of the pairing scheme to its first Grassmannian. -/
@[reassoc (attr := simp)]
theorem standardSymplecticChainProjection_left_comp_subschemeι (ha : StrictMono a)
    (hdual : ∃ j, a j = -a 0) :
    (standardSymplecticChainProjection (R := R) (π := π) ha hdual).left ≫
        (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subschemeι =
      pairingSchemeπ R _ _ _ _ _ _ _ _ 0 :=
  firstSummandLift_subschemeι ha hdual

/-- Postcomposition with the projection to the isotropic Grassmannian of the first lattice is a
bijection on affine points wherever the period parameter is invertible. -/
theorem comp_standardSymplecticChainProjection_bijective (ha : StrictMono a)
    (hdual : ∃ j, a j = -a 0) (hπ : IsUnit (algebraMap R A π)) :
    Function.Bijective (fun f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a ↦ f ≫ standardSymplecticChainProjection ha hdual) := by
  have hGL := comp_standardChainProjection_bijective π a hπ m
  constructor
  · intro f g hfg
    -- forgetting the annihilator conditions reduces injectivity to the incidence scheme for `GL`
    have : Mono (pairingSchemeι R (Fin (m + m) → R) (fun _ ↦ m) (finRotate (r + 1)) id
        (standardChainTransition R π a)
        (fun p : {p : Fin (r + 1) × Fin (r + 1) // a p.2 = -a p.1} ↦ p.val.1) (fun p ↦ p.val.2)
        fun _ ↦ toBilin' (JAntidiag m R)) := Over.mono_of_mono_left _
    refine (cancel_mono (pairingSchemeι R _ _ _ _ _ _ _ _)).mp
      (hGL.injective (Over.OverMorphism.ext ?_))
    have h := congrArg (· ≫ (schemeIsotropicLocus m
      (standardLatticeForm R π m (a 0))).subschemeι) (congrArg Over.Hom.left hfg)
    simpa using h
  · intro g
    -- an isotropic point is a point of the Grassmannian, so it lifts to a chain for `GL`
    let g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        Over.mk (toSpec R (Fin (m + m) → R) m) :=
      Over.homMk (g.left ≫ (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subschemeι)
        ((Category.assoc _ _ _).trans (Over.w g))
    obtain ⟨f, hf⟩ := hGL.surjective g'
    have hN : toSchemeHom ((transitionSchemeHomEquiv f).val 0) =
        g.left ≫ (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subschemeι := by
      rw [toSchemeHom_transitionSchemeHomEquiv_apply]
      simpa [g'] using congrArg Over.Hom.left hf
    let N := (schemeIsotropicLocusHomEquiv m (standardLatticeForm R π m (a 0)) A).symm
      ⟨g.left, Over.w g⟩
    have h₀ : (transitionSchemeHomEquiv f).val 0 = N.val := toSchemeHom_injective <|
      hN.trans (toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply
        (standardLatticeForm R π m (a 0)) ⟨g.left, Over.w g⟩).symm
    -- its first summand is isotropic, so the chain satisfies every annihilator condition
    refine ⟨pairingSchemeHomEquiv.symm ⟨(transitionSchemeHomEquiv f).val,
      (transitionSchemeHomEquiv f).property, fun p _ hx _ hy ↦
        standardChain_toBilin'_JAntidiag_apply_eq_zero_of_le_orthogonal hπ
          (N := fun i ↦ ((transitionSchemeHomEquiv f).val i).toSubmodule)
          (transitionSchemeHomEquiv f).property (h₀ ▸ N.property) p.property hx hy⟩,
      Over.OverMorphism.ext ?_⟩
    rw [← cancel_mono (schemeIsotropicLocus m (standardLatticeForm R π m (a 0))).subschemeι,
      Over.comp_left, Category.assoc, standardSymplecticChainProjection_left_comp_subschemeι,
      pairingSchemeHomEquiv_symm_apply_π, hN]

/-- **The generic fibre of the symplectic incidence scheme.** For a strictly increasing chain
containing the dual of its first lattice, the projection to the isotropic Grassmannian of the
first lattice becomes an isomorphism after any base change that makes the period parameter
invertible. In particular, over a discrete valuation ring with uniformizer `π`, the generic fibre
of the symplectic local model is the Lagrangian Grassmannian of the symplectic space. -/
theorem isIso_pullback_map_standardSymplecticChainProjection (ha : StrictMono a)
    (hdual : ∃ j, a j = -a 0) {K : Type u} [CommRing K] [Algebra R K]
    (hπ : IsUnit (algebraMap R K π)) :
    IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
      (standardSymplecticChainProjection (R := R) (π := π) ha hdual)) := by
  refine Over.Hom.isIso_pullback_map_of_bijective _ fun A _ _ _ _ ↦
    comp_standardSymplecticChainProjection_bijective ha hdual ?_
  rw [IsScalarTower.algebraMap_apply R K A]
  exact hπ.map (algebraMap K A)

end TauCeti.AlgebraicGeometry
