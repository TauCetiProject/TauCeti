/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Isometry
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic

/-!
# Witt's theorems for the unitary group of a hermitian matrix

Let `K` be a field with an involution `star` that is not the identity and `A` a left-separating
hermitian matrix over `K`, with form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. The unitary group `U(A)` is
the isometry group of this form (`Matrix.unitaryGroupOf.equivIsometryGroup`, an element `g`
acting on `n → K` by `x ↦ g *ᵥ x`), the form of the hermitian space
`TauCeti.SignedHermitianSpace.ofMatrix A`. For a vector `v` and a unit `s` with
`s + star s = ⟨v, v⟩`, the quasi-reflection `x ↦ x - s⁻¹ ⟨v, x⟩ v` of `U(A)`
(`Matrix.unitaryGroupOf.quasiReflection`) is the quasi-reflection of this hermitian space
(`Matrix.unitaryGroupOf.equivIsometryGroup_quasiReflection`).

Witt's theorems for signed hermitian spaces then hold for `U(A)`, in a subgroup `G` of `U(A)`
containing every quasi-reflection. Two `n × m` frames `X` and `Y`, with linearly independent
columns and the same Gram matrix `Xᴴ A X = Yᴴ A Y`, satisfy `g X = Y` for some `g ∈ G`, by
`TauCeti.SignedHermitianSpace.exists_mem_quasiReflectionSubgroup_apply_eq`. For `A` invertible,
the quasi-reflections generate `U(A)`, by
`TauCeti.SignedHermitianSpace.quasiReflectionSubgroup_eq_isometryGroup`: such a `G` is all of
`U(A)`.

## Main results

* `Matrix.unitaryGroupOf.equivIsometryGroup_quasiReflection`: quasi-reflections of `U(A)` are
  the quasi-reflections of `TauCeti.SignedHermitianSpace.ofMatrix A`.
* `Matrix.unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq`: frames with the same
  Gram matrix differ by an element of `G` (Witt).
* `Matrix.unitaryGroupOf.orbit_subset_gramFiber`: the frames in the orbit of `X` under `U(A)`
  have the Gram matrix of `X`.
* `Matrix.unitaryGroupOf.orbit_eq_gramFiber_of_isUnit`: the frames whose Gram matrix is a given
  invertible one form a single orbit of `U(A)` (Witt).
* `Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`: a subgroup of `U(A)` containing every
  quasi-reflection is `⊤` (Witt).

## Attribution

Adapted from `New.witt_of_quasiReflection_mem` in `src/Lib/Adelic/Witt/WittTheorem.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean), whose proof
lets matrices act on `n → K` and applies Witt's theorem for signed hermitian spaces. Here that
action is the isomorphism `equivIsometryGroup`.

`orbit_eq_gramFiber_of_isUnit` follows `New.Space.gram_eq_iff_mem_orbit` in
`Lib/Weil/Periods/DescentVanishing.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Matrix

namespace Matrix

namespace unitaryGroupOf

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n K}

/-- The isometry of the form of `A` given by the quasi-reflection of `U(A)` along `v` with
parameter `s` is the quasi-reflection along `v` with parameter `s` of the hermitian space
`TauCeti.SignedHermitianSpace.ofMatrix A`. -/
theorem equivIsometryGroup_quasiReflection (hA : A.IsHermitian) (hSep : A.SeparatingLeft)
    (v : n → K) (s : Kˣ) (hs : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v) :
    (equivIsometryGroup A (quasiReflection hA v s hs) : (n → K) ≃ₗ[K] (n → K)) =
      (TauCeti.SignedHermitianSpace.ofMatrix A hA hSep).quasiReflection v s
        (by simpa [starRingEnd_apply] using hs) := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [equivIsometryGroup_apply, quasiReflection_mulVec,
    TauCeti.SignedHermitianSpace.quasiReflection_apply, Units.val_inv_eq_inv_val]
  simp only [TauCeti.SignedHermitianSpace.ofMatrix_form_apply]

/-- Every product of quasi-reflections of `TauCeti.SignedHermitianSpace.ofMatrix A` is the isometry
of an element of a subgroup `G` of `U(A)` that contains every quasi-reflection of `U(A)`. -/
private theorem quasiReflectionSubgroup_le_map (hA : A.IsHermitian) (hSep : A.SeparatingLeft)
    {G : Subgroup (unitaryGroupOf A)} (hG : ∀ v s hs, quasiReflection hA v s hs ∈ G) :
    (TauCeti.SignedHermitianSpace.ofMatrix A hA hSep).quasiReflectionSubgroup ≤
      G.map ((Matrix.toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) A).isometryGroup.subtype.comp
        (equivIsometryGroup A).toMonoidHom) :=
  (TauCeti.SignedHermitianSpace.ofMatrix A hA hSep).quasiReflectionSubgroup_le_iff.2 fun v s hs ↦ by
    have hs' : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v := by
      simpa [starRingEnd_apply] using hs
    exact Subgroup.mem_map.2
      ⟨quasiReflection hA v s hs', hG v s hs', equivIsometryGroup_quasiReflection hA hSep v s hs'⟩

/-- **Witt's theorem for frames.** Over a field whose involution is not the identity, let `A` be a
left-separating hermitian matrix and `G` a subgroup of `U(A)` containing every quasi-reflection.
If the `n × m` matrices `X` and `Y` have linearly independent columns (`X *ᵥ ·` and `Y *ᵥ ·` are
injective) and the same Gram matrix, `Xᴴ A X = Yᴴ A Y`, then `g X = Y` for some `g ∈ G`. -/
theorem exists_mem_mul_eq_of_conjTranspose_mul_mul_eq (hσ : ∃ z : K, star z ≠ z)
    (hA : A.IsHermitian) (hSep : A.SeparatingLeft) {G : Subgroup (unitaryGroupOf A)}
    (hG : ∀ v s hs, quasiReflection hA v s hs ∈ G) {m : Type*} [Fintype m]
    {X Y : Matrix n m K} (hX : Function.Injective X.mulVec) (hY : Function.Injective Y.mulVec)
    (hXY : Xᴴ * A * X = Yᴴ * A * Y) : ∃ g ∈ G, ((g : GL n K) : Matrix n n K) * X = Y := by
  classical
  let H := TauCeti.SignedHermitianSpace.ofMatrix A hA hSep
  -- The columns of a matrix `Z` have Gram matrix `Zᴴ A Z` in `H`.
  have hgram (Z : Matrix n m K) (i j : m) : H.form (Z.col i) (Z.col j) = (Zᴴ * A * Z) i j := by
    simp only [H, TauCeti.SignedHermitianSpace.ofMatrix_form_apply, ← mulVec_single_one]
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec]
    simp [Pi.star_single]
  -- By Witt's theorem, a product of quasi-reflections of `H` sends the columns of `X` to those
  -- of `Y`; it is the isometry of some `g ∈ G`.
  obtain ⟨q, hq, hqXY⟩ := H.exists_mem_quasiReflectionSubgroup_apply_eq
    (by simpa [starRingEnd_apply] using hσ) (Matrix.mulVec_injective_iff.1 hX)
    (Matrix.mulVec_injective_iff.1 hY) fun i j ↦ by rw [hgram, hgram, hXY]
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 (quasiReflectionSubgroup_le_map hA hSep hG hq)
  refine ⟨g, hg, Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
  rw [← mulVec_mulVec, mulVec_single_one, mulVec_single_one, ← hqXY i]
  simp

/-- The frames in the orbit of a frame `X` under `U(A)` have the Gram matrix `Xᴴ A X` of `X`. -/
theorem orbit_subset_gramFiber {m : Type*} (X : Matrix n m K) :
    MulAction.orbit (unitaryGroupOf A) X ⊆ {Y | Yᴴ * A * Y = Xᴴ * A * X} := by
  rintro _ ⟨γ, rfl⟩
  have hγ : star (γ.val : Matrix n n K) * A * (γ.val : Matrix n n K) = A :=
    mem_unitaryGroupOf_iff.1 γ.property
  rw [Set.mem_ofPred_eq]
  simp only [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def]
  exact conjTranspose_mul_mul_mul_of_star_mul_mul_eq hγ X X

/-- **Frames with the same invertible Gram matrix form one orbit** (Witt). Over a field whose
involution is not the identity, let `A` be a left-separating hermitian matrix. The `n × m` frames
`Y` with the same Gram matrix `Yᴴ A Y = Xᴴ A X` as a frame `X` with invertible Gram matrix are
exactly the frames in the orbit of `X` under `U(A)`. -/
theorem orbit_eq_gramFiber_of_isUnit (hσ : ∃ z : K, star z ≠ z) (hA : A.IsHermitian)
    (hSep : A.SeparatingLeft) {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix n m K)
    (hX : IsUnit (Xᴴ * A * X)) :
    MulAction.orbit (unitaryGroupOf A) X = {Y | Yᴴ * A * Y = Xᴴ * A * X} := by
  ext Y
  constructor
  · exact fun hY ↦ orbit_subset_gramFiber X hY
  · intro hY
    rw [Set.mem_ofPred_eq] at hY
    -- A frame with invertible Gram matrix has linearly independent columns.
    have hinj {Z : Matrix n m K} (hZ : IsUnit (Zᴴ * A * Z)) : Function.Injective Z.mulVec :=
      mulVec_injective_iff.mpr ((Matrix.nonsingular_iff_det_ne_zero.mpr
        ((isUnit_iff_isUnit_det _).mp hZ).ne_zero).linearIndependent_col_of_mul)
    obtain ⟨g, -, hg⟩ := exists_mem_mul_eq_of_conjTranspose_mul_mul_eq hσ hA hSep
      (fun _ _ _ ↦ Subgroup.mem_top _) (hinj hX) (hinj (hY.symm ▸ hX)) hY.symm
    refine ⟨g, ?_⟩
    simp only [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def]
    exact hg

/-- **Quasi-reflections generate the unitary group** (Witt). Over a field whose involution is not
the identity, a subgroup of the unitary group of an invertible hermitian matrix `A` that contains
every quasi-reflection is the whole unitary group. -/
theorem eq_top_of_quasiReflection_mem (hσ : ∃ z : K, star z ≠ z) (hA : A.IsHermitian)
    (hAu : IsUnit A) {G : Subgroup (unitaryGroupOf A)}
    (hG : ∀ v s hs, quasiReflection hA v s hs ∈ G) : G = ⊤ := by
  have hSep : A.SeparatingLeft :=
    (Nondegenerate.of_det_ne_zero ((isUnit_iff_isUnit_det A).mp hAu).ne_zero).separatingLeft
  refine eq_top_iff.2 fun γ _ ↦ ?_
  -- The isometry of `γ` lies in the unitary group of `ofMatrix A`, which the quasi-reflections
  -- generate.
  have hγ : (equivIsometryGroup A γ : (n → K) ≃ₗ[K] (n → K)) ∈
      (TauCeti.SignedHermitianSpace.ofMatrix A hA hSep).quasiReflectionSubgroup := by
    rw [TauCeti.SignedHermitianSpace.quasiReflectionSubgroup_eq_isometryGroup _
        (by simpa [starRingEnd_apply] using hσ),
      TauCeti.SignedHermitianSpace.ofMatrix_form]
    exact (equivIsometryGroup A γ).property
  obtain ⟨g, hg, hgγ⟩ := Subgroup.mem_map.1 (quasiReflectionSubgroup_le_map hA hSep hG hγ)
  rwa [Subtype.val_injective.comp (equivIsometryGroup A).injective hgγ] at hg

end unitaryGroupOf

end Matrix
