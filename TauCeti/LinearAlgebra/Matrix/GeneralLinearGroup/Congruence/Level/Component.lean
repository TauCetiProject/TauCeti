/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2K0`, the congruence level of `GL₂(A)` compared with the principal component; it also
-- brings `Matrix.GeneralLinearGroup.diagonal` and the action of `GL₂(K)` on the submodules of `K²`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
-- Fractional ideals and their inverses give the entry conditions.
public import Mathlib.RingTheory.FractionalIdeal.Inverse
-- Non-public: a group element stabilizes a submodule when it and its inverse carry it into itself.
import TauCeti.Algebra.Module.Submodule.Pointwise
-- Non-public: fractional ideals as additive subgroups, membership rules for their products, and
-- the integrality of `2 × 2` determinants with entries in `A`, `𝔞⁻¹` and `𝔞`.
import TauCeti.RingTheory.FractionalIdeal.Basic
import TauCeti.RingTheory.FractionalIdeal.Inverse

/-!
# The component groups `Γ₀(𝔫, 𝔞)` of `GL₂` over a fraction field

Let `A` be a domain with fraction field `K`, let `𝔫` be an ideal of `A` and `𝔞` a fractional
ideal. The **component group**

```text
Γ₀(𝔫, 𝔞) = {(a b; c d) ∈ GL₂(K) : a, d ∈ A, b ∈ 𝔞⁻¹, c ∈ 𝔞𝔫, det ∈ Aˣ}
```

(`TauCeti.Gamma0Component 𝔫 𝔞`) is the stabilizer in `GL₂(K)` of the pair of column submodules
`A ⊕ 𝔞 ⊇ A ⊕ 𝔞𝔫` when `𝔞` is invertible. For `𝔫 ≠ 0` both submodules span `K²` over `K`; they are
lattices, that is finitely generated as well, when `𝔫` is finitely generated (for instance over a
Noetherian domain), an invertible `𝔞` being finitely generated already. For `𝔞 = A` it is the
image of the congruence group `Γ₀(𝔫) = {γ ∈ GL₂(A) : γ₂₁ ∈ 𝔫}`. For `K` an imaginary
quadratic field, `A` its ring of integers and `𝔫 ≠ 0`, the groups `Γ₀(𝔫, 𝔞)` for representatives
`𝔞` of the ideal classes are the level-`𝔫` Bianchi groups, one for each component of the
level-`𝔫` Bianchi orbifold when the class number exceeds one. Conjugation by `diag(1, x)`
identifies `Γ₀(𝔫, 𝔞)` with `Γ₀(𝔫, x𝔞)`, so up to conjugacy the group depends only on the class
of `𝔞`.

## Main definitions

* `TauCeti.Gamma0Component 𝔫 𝔞`: the component group `Γ₀(𝔫, 𝔞) ≤ GL₂(K)`.
* `TauCeti.Gamma0Component.lattice 𝔞`: the column submodule `A ⊕ 𝔞` of `K²`.

## Main results

* `TauCeti.Gamma0Component.mem_iff`: the entry conditions defining `Γ₀(𝔫, 𝔞)`.
* `TauCeti.Gamma0Component_mono_left`: `Γ₀(𝔫, 𝔞)` grows with the level `𝔫`.
* `TauCeti.Gamma0Component.lattice_le_lattice_iff`: `A ⊕ 𝔟 ≤ A ⊕ 𝔞` exactly when `𝔟 ≤ 𝔞`.
* `TauCeti.Gamma0Component.diagGL_smul_lattice`: `diag(1, x)` carries `A ⊕ 𝔞` onto `A ⊕ x𝔞`.
* `TauCeti.Gamma0Component.map_GL2K0`: `Γ₀(𝔫, A)` is the image of `Γ₀(𝔫) = K₀(𝔫) ≤ GL₂(A)`.
* `TauCeti.Gamma0Component.map_conj_diagGL`: conjugation by `diag(1, x)` carries `Γ₀(𝔫, 𝔞)`
  onto `Γ₀(𝔫, x𝔞)`.
* `TauCeti.Gamma0Component.smul_lattice`, `TauCeti.Gamma0Component.smul_lattice_mul`: every
  element of `Γ₀(𝔫, 𝔞)` fixes `A ⊕ 𝔞` and `A ⊕ 𝔞𝔫`, for every fractional ideal `𝔞`.
* `TauCeti.Gamma0Component.stabilizer_lattice_inf_stabilizer_lattice`: for invertible `𝔞`,
  `Γ₀(𝔫, 𝔞)` is the stabilizer of the pair of column submodules `(A ⊕ 𝔞, A ⊕ 𝔞𝔫)`.
* `TauCeti.Gamma0Component.stabilizer_lattice_one`: the stabilizer of `A ⊕ A` is the image of
  `GL₂(A)`.
* `TauCeti.Gamma0Component.stabilizer_lattice_inf_stabilizer_lattice_inf_range`: for nonzero `𝔞`,
  the elements of the image of `GL₂(A)` fixing `A ⊕ 𝔞` and `A ⊕ 𝔞𝔫` are those of `Γ₀(𝔫, 𝔞)`.

## References

* J. Bygott, *Modular forms and modular symbols over imaginary quadratic fields*, PhD thesis,
  University of Exeter, 1998.
* M. P. Lingham, *Modular forms and elliptic curves over imaginary quadratic fields*, PhD thesis,
  University of Nottingham, 2005.
-/

public section

open Matrix FractionalIdeal
open scoped Pointwise nonZeroDivisors

namespace TauCeti

variable {A : Type*} [CommRing A] {K : Type*}

namespace Gamma0Component

/-! ### The column submodules `A ⊕ 𝔞`

The construction and the stabilizer argument follow the integral column lattice `A ⊕ I` of `A²`
and its stabilizer `K₀(I)` (`TauCeti.GL2K0.lattice`, `TauCeti.GL2K0.smul_lattice_le` and
`TauCeti.GL2K0.stabilizer_lattice`), with the ideal `I` of `A` replaced by a fractional ideal and
`GL₂(A)` by `GL₂(K)`. -/

section CommRing

variable [CommRing K] [Algebra A K]

/-- The **column submodule `A ⊕ 𝔞`** of `K²`: the vectors whose first coordinate lies in `A` and
whose second lies in `𝔞`. When `K` is a field it spans `K²` over `K` exactly when `𝔞 ≠ 0`, and it
is then a lattice in `K²` (finitely generated as well) exactly when `𝔞` is finitely generated. -/
def lattice (𝔞 : FractionalIdeal A⁰ K) : Submodule A (Fin 2 → K) :=
  Submodule.pi Set.univ ![((1 : FractionalIdeal A⁰ K) : Submodule A K), (𝔞 : Submodule A K)]

@[simp]
theorem mem_lattice {𝔞 : FractionalIdeal A⁰ K} {v : Fin 2 → K} :
    v ∈ lattice 𝔞 ↔ v 0 ∈ (1 : FractionalIdeal A⁰ K) ∧ v 1 ∈ 𝔞 := by
  simp only [lattice, Submodule.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mem_coeToSubmodule]

/-- Inclusion of column submodules is inclusion of fractional ideals: `A ⊕ 𝔟 ≤ A ⊕ 𝔞` exactly
when `𝔟 ≤ 𝔞`. -/
@[simp]
theorem lattice_le_lattice_iff {𝔞 𝔟 : FractionalIdeal A⁰ K} : lattice 𝔟 ≤ lattice 𝔞 ↔ 𝔟 ≤ 𝔞 := by
  refine ⟨fun h y hy ↦ ?_, fun h v hv ↦
    mem_lattice.mpr ⟨(mem_lattice.mp hv).1, h (mem_lattice.mp hv).2⟩⟩
  have hv : (Pi.single 1 y : Fin 2 → K) ∈ lattice 𝔟 :=
    mem_lattice.mpr ⟨by simp, by simpa using hy⟩
  simpa using (mem_lattice.mp (h hv)).2

/-- The column submodule `A ⊕ 𝔞` is finitely generated when `𝔞` is. -/
theorem fg_lattice {𝔞 : FractionalIdeal A⁰ K} (h𝔞 : (𝔞 : Submodule A K).FG) :
    (lattice 𝔞).FG :=
  Submodule.fg_pi <| Fin.forall_fin_two.mpr ⟨fg_of_isUnit 1 isUnit_one, h𝔞⟩

variable [IsLocalization A⁰ K] in
/-- **Diagonal transport of column submodules**: `diag(1, x)` carries `A ⊕ 𝔞` onto `A ⊕ x𝔞`. -/
theorem diagGL_smul_lattice (x : Kˣ) (𝔞 : FractionalIdeal A⁰ K) :
    GeneralLinearGroup.diagonal ![1, x] • lattice 𝔞 = lattice (spanSingleton A⁰ (x : K) * 𝔞) := by
  ext v
  refine Submodule.mem_pointwise_smul_iff_inv_smul_mem.trans ?_
  rw [← map_inv, Units.smul_def, Matrix.smul_eq_mulVec, GeneralLinearGroup.coe_diagonal_apply,
      mem_lattice, mem_lattice,
    mem_singleton_mul]
  simp only [Matrix.mulVec_diagonal, Pi.inv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_one, Units.val_one, one_mul]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · rw [← mul_assoc, Units.mul_inv, one_mul]
  · rwa [hxy, ← mul_assoc, Units.inv_mul, one_mul]

/-- A matrix `(a b; c d)` with `a, d ∈ A`, `b 𝔟 ⊆ A` and `c ∈ 𝔟` carries `A ⊕ 𝔟` into itself. -/
private theorem smul_lattice_le {γ : GL (Fin 2) K} {𝔟 : FractionalIdeal A⁰ K}
    (h00 : γ 0 0 ∈ (1 : FractionalIdeal A⁰ K)) (h11 : γ 1 1 ∈ (1 : FractionalIdeal A⁰ K))
    (h01 : ∀ y ∈ 𝔟, γ 0 1 * y ∈ (1 : FractionalIdeal A⁰ K)) (h10 : γ 1 0 ∈ 𝔟) :
    γ • lattice 𝔟 ≤ lattice 𝔟 := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  rw [mem_lattice] at hv ⊢
  rw [Units.smul_def, Matrix.smul_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨add_mem (mul_mem_of_mem_one_left h00 hv.1) (h01 _ hv.2),
    add_mem (mul_mem_of_mem_one_right h10 hv.1) (mul_mem_of_mem_one_left h11 hv.2)⟩

/-- A matrix carrying `A ⊕ 𝔟` into itself has `a ∈ A`, `c ∈ 𝔟`, `b 𝔟 ⊆ A` and `d 𝔟 ⊆ 𝔟`. -/
private theorem entries_of_smul_lattice_le {γ : GL (Fin 2) K} {𝔟 : FractionalIdeal A⁰ K}
    (h : γ • lattice 𝔟 ≤ lattice 𝔟) :
    γ 0 0 ∈ (1 : FractionalIdeal A⁰ K) ∧ γ 1 0 ∈ 𝔟 ∧
      ∀ y ∈ 𝔟, γ 0 1 * y ∈ (1 : FractionalIdeal A⁰ K) ∧ γ 1 1 * y ∈ 𝔟 := by
  have key (v : Fin 2 → K) (hv : v ∈ lattice 𝔟) :
      ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 0 ∈ (1 : FractionalIdeal A⁰ K) ∧
        ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 1 ∈ 𝔟 := by
    have hγv := h (Submodule.smul_mem_pointwise_smul v γ _ hv)
    rwa [Units.smul_def, Matrix.smul_eq_mulVec, mem_lattice] at hγv
  have h₀ := key (Pi.single 0 1)
    (mem_lattice.mpr ⟨by simpa using one_mem_one A⁰, by simp⟩)
  rw [Matrix.mulVec_single_one] at h₀
  refine ⟨h₀.1, h₀.2, fun y hy ↦ ?_⟩
  have h₁ := key (Pi.single 1 y)
    (mem_lattice.mpr ⟨by simp, by simpa using hy⟩)
  rw [Matrix.mulVec_single] at h₁
  simpa [mul_comm y] using h₁

end CommRing

end Gamma0Component

variable [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K]

variable (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K)

/-- The **component group** `Γ₀(𝔫, 𝔞) ≤ GL₂(K)` of level `𝔫` and component `𝔞`: the invertible
matrices `(a b; c d)` with `a, d ∈ A`, `b ∈ 𝔞⁻¹`, `c ∈ 𝔞𝔫` and determinant a unit of `A`. For
invertible `𝔞` it is the stabilizer of the pair of column submodules `A ⊕ 𝔞 ⊇ A ⊕ 𝔞𝔫`
(`TauCeti.Gamma0Component.stabilizer_lattice_inf_stabilizer_lattice`). For `𝔞 = 0` the inverse
`𝔞⁻¹` is Mathlib's junk value `0`, and the group consists of the diagonal matrices with entries
in `Aˣ`. -/
def Gamma0Component : Subgroup (GL (Fin 2) K) where
  carrier := {γ | γ 0 0 ∈ (1 : FractionalIdeal A⁰ K) ∧ γ 1 1 ∈ (1 : FractionalIdeal A⁰ K) ∧
    γ 0 1 ∈ 𝔞⁻¹ ∧ γ 1 0 ∈ 𝔞 * 𝔫 ∧ ∃ u : Aˣ, algebraMap A K u = (γ : Matrix (Fin 2) (Fin 2) K).det}
  one_mem' := ⟨by simp, by simp, by simp,
    by simp, 1, by simp⟩
  mul_mem' {γ δ} hγ hδ := by
    obtain ⟨g00, g11, g01, g10, u, hu⟩ := hγ
    obtain ⟨d00, d11, d01, d10, v, hv⟩ := hδ
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_mul]
    refine ⟨add_mem (mul_mem_of_mem_one_left g00 d00)
        (mul_mem_one_of_mem_inv g01 (mem_of_mem_mul_coeIdeal d10)),
      add_mem (mul_comm (δ 0 1) (γ 1 0) ▸
        mul_mem_one_of_mem_inv d01 (mem_of_mem_mul_coeIdeal g10)) (mul_mem_of_mem_one_left g11 d11),
      add_mem (mul_mem_of_mem_one_left g00 d01) (mul_mem_of_mem_one_right g01 d11),
      add_mem (mul_mem_of_mem_one_right g10 d00) (mul_mem_of_mem_one_left g11 d10), u * v, ?_⟩
    rw [Units.val_mul, map_mul, hu, hv]
  inv_mem' {γ} hγ := by
    obtain ⟨g00, g11, g01, g10, u, hu⟩ := hγ
    -- `γ⁻¹ = (det γ)⁻¹ • adj γ`, and `(det γ)⁻¹` is the image of the unit `u⁻¹`.
    have hdet : ((γ : Matrix (Fin 2) (Fin 2) K).det)⁻¹ = algebraMap A K ↑u⁻¹ := by
      rw [← hu, map_units_inv]
    have hinv : ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        algebraMap A K ↑u⁻¹ • !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', hdet]
    have hu' : algebraMap A K ↑u⁻¹ ∈ (1 : FractionalIdeal A⁰ K) := coe_mem_one _ _
    refine ⟨?_, ?_, ?_, ?_, u⁻¹, ?_⟩
    · simpa [hinv] using mul_mem_of_mem_one_left hu' g11
    · simpa [hinv] using mul_mem_of_mem_one_left hu' g00
    · simpa [hinv] using mul_mem_of_mem_one_left hu' (neg_mem g01)
    · simpa [hinv] using mul_mem_of_mem_one_left hu' (neg_mem g10)
    · rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet]

namespace Gamma0Component

variable {𝔫 𝔞}

/-- **Membership in `Γ₀(𝔫, 𝔞)`**: `a, d ∈ A`, `b ∈ 𝔞⁻¹`, `c ∈ 𝔞𝔫`, and the determinant is the
image of a unit of `A`. -/
@[simp]
theorem mem_iff {γ : GL (Fin 2) K} :
    γ ∈ Gamma0Component 𝔫 𝔞 ↔ γ 0 0 ∈ (1 : FractionalIdeal A⁰ K) ∧
      γ 1 1 ∈ (1 : FractionalIdeal A⁰ K) ∧ γ 0 1 ∈ 𝔞⁻¹ ∧ γ 1 0 ∈ 𝔞 * 𝔫 ∧
      ∃ u : Aˣ, algebraMap A K u = (γ : Matrix (Fin 2) (Fin 2) K).det :=
  Iff.rfl

end Gamma0Component

/-- `Γ₀(𝔫, 𝔞)` grows with the level: `Γ₀(𝔫, 𝔞) ≤ Γ₀(𝔪, 𝔞)` for `𝔫 ≤ 𝔪`. -/
theorem Gamma0Component_mono_left : Monotone fun 𝔫 : Ideal A ↦ Gamma0Component 𝔫 𝔞 := by
  intro 𝔫 𝔪 h γ hγ
  obtain ⟨h00, h11, h01, h10, hdet⟩ := Gamma0Component.mem_iff.mp hγ
  have h𝔞 : 𝔞 * 𝔫 ≤ 𝔞 * 𝔪 := by gcongr
  exact Gamma0Component.mem_iff.mpr ⟨h00, h11, h01, h𝔞 h10, hdet⟩

namespace Gamma0Component

variable {𝔞}

/-- **The principal component is `Γ₀(𝔫)`**: `Γ₀(𝔫, A)` is the image of the congruence level
`K₀(𝔫) = {γ ∈ GL₂(A) : γ₂₁ ∈ 𝔫}` under `GL₂(A) → GL₂(K)`. -/
theorem map_GL2K0 :
    (GL2K0 𝔫).map (GeneralLinearGroup.map (algebraMap A K)) = Gamma0Component 𝔫 1 := by
  ext γ
  simp only [Subgroup.mem_map, mem_iff, one_mul, inv_eq, FractionalIdeal.div_one, mem_one_iff,
    mem_coeIdeal]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simp only [GeneralLinearGroup.map_apply]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, GL2K0.mem_iff.mp hg, rfl⟩,
      GeneralLinearGroup.det g,
      (congrArg Units.val (GeneralLinearGroup.map_det (algebraMap A K) g)).symm⟩
  · rintro ⟨h00, h11, h01, ⟨c, hc, h10⟩, u, hu⟩
    -- Lift the four integral entries to a matrix `M` over `A`.
    have h : ∀ i j, ∃ r : A, algebraMap A K r = γ i j := by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨h00, h01⟩, ⟨_, h10⟩, h11⟩
    choose M hM using h
    have hMγ : (Matrix.of M).map (algebraMap A K) = γ := by
      ext i j
      exact hM i j
    have hdet : (Matrix.of M).det = u := by
      apply IsFractionRing.injective A K
      rw [hu, RingHom.map_det]
      exact congrArg Matrix.det hMγ
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ u.isUnit)
    refine ⟨g, ?_, GeneralLinearGroup.ext fun i j ↦ ?_⟩
    · rw [GL2K0.mem_iff, hg, Matrix.of_apply,
        IsFractionRing.injective A K ((hM 1 0).trans h10.symm)]
      exact hc
    · rw [GeneralLinearGroup.map_apply, hg, Matrix.of_apply, hM]

/-- Conjugation by `diag(1, x)` multiplies the upper-right entry by `x⁻¹` and the lower-left entry
by `x`, and so carries `Γ₀(𝔫, 𝔞)` into `Γ₀(𝔫, x𝔞)`. It is a `simp` lemma with priority over
`TauCeti.Gamma0Component.mem_iff`, so that `simp` cancels the conjugation instead of expanding the
membership into entry conditions. -/
@[simp high]
theorem diagGL_mul_mul_inv_mem_iff (x : Kˣ) {γ : GL (Fin 2) K} :
    GeneralLinearGroup.diagonal ![1, x] * γ * (GeneralLinearGroup.diagonal ![1, x])⁻¹ ∈
        Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞) ↔
      γ ∈ Gamma0Component 𝔫 𝔞 := by
  have hx : (x : K) ≠ 0 := x.ne_zero
  have h11 : (x : K) * γ 1 1 * ((x⁻¹ : Kˣ) : K) = γ 1 1 := by
    rw [mul_right_comm, Units.mul_inv, one_mul]
  rw [mem_iff, mem_iff]
  simp only [diagGL_mul_mul_inv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_one, inv_one, one_mul, mul_one, h11, Units.val_mul, Matrix.det_units_conj]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr ?_ (and_congr ?_ Iff.rfl)
  · -- The upper-right entry: `b x⁻¹ ∈ (x𝔞)⁻¹ ↔ b ∈ 𝔞⁻¹`.
    rcases eq_or_ne 𝔞 0 with rfl | h𝔞
    · simp [inv_zero', mem_zero_iff, hx]
    have hx𝔞 : spanSingleton A⁰ (x : K) * 𝔞 ≠ 0 :=
      mul_ne_zero (spanSingleton_ne_zero_iff.mpr hx) h𝔞
    simp only [mem_inv_iff hx𝔞, mem_inv_iff h𝔞, mem_singleton_mul, forall_exists_index,
      and_imp]
    refine ⟨fun h y hy ↦ ?_, fun h z y hy hz ↦ ?_⟩
    · simpa [mul_assoc, hx] using h _ y hy rfl
    · rw [hz, mul_assoc, ← mul_assoc ((x⁻¹ : Kˣ) : K), Units.inv_mul, one_mul]
      exact h y hy
  · -- The lower-left entry: `x c ∈ x𝔞𝔫 ↔ c ∈ 𝔞𝔫`.
    rw [mul_assoc, mem_singleton_mul]
    exact ⟨fun ⟨z, hz, h⟩ ↦ mul_left_cancel₀ hx h ▸ hz, fun h ↦ ⟨_, h, rfl⟩⟩

/-- **Conjugation between components**: conjugation by `diag(1, x)` carries `Γ₀(𝔫, 𝔞)` onto
`Γ₀(𝔫, x𝔞)`. In particular the conjugacy class of `Γ₀(𝔫, 𝔞)` in `GL₂(K)` depends only on the
class of `𝔞` modulo principal fractional ideals. -/
theorem map_conj_diagGL (x : Kˣ) :
    (Gamma0Component 𝔫 𝔞).map (MulAut.conj (GeneralLinearGroup.diagonal ![1, x])).toMonoidHom =
      Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞) := by
  ext γ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, ← diagGL_mul_mul_inv_mem_iff 𝔫 x]
  group

/-! ### `Γ₀(𝔫, 𝔞)` as the stabilizer of a pair of column submodules -/

variable {𝔫}

/-- Every element of `Γ₀(𝔫, 𝔞)` carries `A ⊕ 𝔞` and `A ⊕ 𝔞𝔫` into themselves. -/
private theorem smul_lattice_le_of_mem {γ : GL (Fin 2) K} (hγ : γ ∈ Gamma0Component 𝔫 𝔞) :
    γ • lattice 𝔞 ≤ lattice 𝔞 ∧
      γ • lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K) ≤ lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K) := by
  obtain ⟨h00, h11, h01, h10, -⟩ := mem_iff.mp hγ
  exact ⟨smul_lattice_le h00 h11 (fun y ↦ mul_mem_one_of_mem_inv h01)
      (mem_of_mem_mul_coeIdeal h10),
    smul_lattice_le h00 h11
      (fun y hy ↦ mul_mem_one_of_mem_inv h01 (mem_of_mem_mul_coeIdeal hy)) h10⟩

/-- Every element of `Γ₀(𝔫, 𝔞)` fixes the column submodule `A ⊕ 𝔞`, for every fractional ideal
`𝔞`. -/
theorem smul_lattice {γ : GL (Fin 2) K} (hγ : γ ∈ Gamma0Component 𝔫 𝔞) :
    γ • lattice 𝔞 = lattice 𝔞 :=
  MulAction.mem_stabilizer_iff.mp <| Submodule.mem_stabilizer_iff_smul_le.mpr
    ⟨(smul_lattice_le_of_mem hγ).1, (smul_lattice_le_of_mem (inv_mem hγ)).1⟩

/-- Every element of `Γ₀(𝔫, 𝔞)` fixes the column submodule `A ⊕ 𝔞𝔫`, for every fractional ideal
`𝔞`. -/
theorem smul_lattice_mul {γ : GL (Fin 2) K} (hγ : γ ∈ Gamma0Component 𝔫 𝔞) :
    γ • lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K) = lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K) :=
  MulAction.mem_stabilizer_iff.mp <| Submodule.mem_stabilizer_iff_smul_le.mpr
    ⟨(smul_lattice_le_of_mem hγ).2, (smul_lattice_le_of_mem (inv_mem hγ)).2⟩

/-- A matrix carrying `A ⊕ 𝔞` and `A ⊕ 𝔞𝔫` into themselves satisfies the entry conditions defining
`Γ₀(𝔫, 𝔞)`, for invertible `𝔞`. -/
private theorem entries_of_smul_lattices_le (h𝔞 : IsUnit 𝔞) {γ : GL (Fin 2) K}
    (hL : γ • lattice 𝔞 ≤ lattice 𝔞)
    (hM : γ • lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K) ≤ lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K)) :
    γ 0 0 ∈ (1 : FractionalIdeal A⁰ K) ∧ γ 1 1 ∈ (1 : FractionalIdeal A⁰ K) ∧
      γ 0 1 ∈ 𝔞⁻¹ ∧ γ 1 0 ∈ 𝔞 * 𝔫 := by
  obtain ⟨h00, -, hL'⟩ := entries_of_smul_lattice_le hL
  obtain ⟨-, h10, -⟩ := entries_of_smul_lattice_le hM
  refine ⟨h00, ?_, (mem_inv_iff h𝔞.ne_zero).mpr fun y hy ↦ (hL' y hy).1, h10⟩
  -- `d 𝔞 ⊆ 𝔞` forces `d ∈ 𝔞 𝔞⁻¹ = A`, since `𝔞` is invertible.
  have h𝔞' : 𝔞 * 𝔞⁻¹ = 1 := (mul_inv_cancel_iff_isUnit K).mpr h𝔞
  have hd : spanSingleton A⁰ (γ 1 1) * 𝔞 ≤ 𝔞 :=
    spanSingleton_mul_le_iff.mpr fun y hy ↦ (hL' y hy).2
  refine spanSingleton_le_iff_mem.mp ?_
  calc spanSingleton A⁰ (γ 1 1) = spanSingleton A⁰ (γ 1 1) * 𝔞 * 𝔞⁻¹ := by
        rw [mul_assoc, h𝔞', mul_one]
    _ ≤ 𝔞 * 𝔞⁻¹ := by gcongr
    _ = 1 := h𝔞'

variable (𝔫) in
/-- **`Γ₀(𝔫, 𝔞)` is the stabilizer of the column submodules `A ⊕ 𝔞 ⊇ A ⊕ 𝔞𝔫`** in `GL₂(K)`,
for an invertible fractional ideal `𝔞`. For `𝔫 ≠ 0` both span `K²` over `K`, and they are lattices
in `K²` when `𝔫` is finitely generated, as over a Noetherian domain. -/
theorem stabilizer_lattice_inf_stabilizer_lattice (h𝔞 : IsUnit 𝔞) :
    MulAction.stabilizer (GL (Fin 2) K) (lattice 𝔞) ⊓
        MulAction.stabilizer (GL (Fin 2) K) (lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K)) =
      Gamma0Component 𝔫 𝔞 := by
  ext γ
  rw [Subgroup.mem_inf]
  refine ⟨fun ⟨hL, hM⟩ ↦ ?_, fun hγ ↦ ⟨MulAction.mem_stabilizer_iff.mpr (smul_lattice hγ),
    MulAction.mem_stabilizer_iff.mpr (smul_lattice_mul hγ)⟩⟩
  obtain ⟨hL, hL'⟩ := Submodule.mem_stabilizer_iff_smul_le.mp hL
  obtain ⟨hM, hM'⟩ := Submodule.mem_stabilizer_iff_smul_le.mp hM
  obtain ⟨h00, h11, h01, h10⟩ := entries_of_smul_lattices_le h𝔞 hL hM
  -- The inverse also carries both submodules into themselves, so both determinants are integral.
  obtain ⟨i00, i11, i01, i10⟩ := entries_of_smul_lattices_le h𝔞 hL' hM'
  obtain ⟨r, hr⟩ := (mem_one_iff A⁰).mp
    ((γ : Matrix (Fin 2) (Fin 2) K).det_fin_two_mem_one_of_mem_inv h00 h11 h01
      (mem_of_mem_mul_coeIdeal h10))
  obtain ⟨s, hs⟩ := (mem_one_iff A⁰).mp
    (((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det_fin_two_mem_one_of_mem_inv i00 i11 i01
      (mem_of_mem_mul_coeIdeal i10))
  have hrs : r * s = 1 := by
    apply IsFractionRing.injective A K
    rw [map_mul, hr, hs, map_one, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.det_one]
  exact mem_iff.mpr ⟨h00, h11, h01, h10, ⟨r, s, hrs, mul_comm s r ▸ hrs⟩, hr⟩

/-- **The stabilizer of `A ⊕ A` is `GL₂(A)`**: an element of `GL₂(K)` fixes the column submodule
`A ⊕ A` exactly when it is the image of an element of `GL₂(A)`. -/
theorem stabilizer_lattice_one :
    MulAction.stabilizer (GL (Fin 2) K) (lattice (1 : FractionalIdeal A⁰ K)) =
      (GeneralLinearGroup.map (algebraMap A K)).range := by
  -- Specialise the stabilizer description to `𝔫 = ⊤` and `𝔞 = 1`: then `A ⊕ 𝔞𝔫 = A ⊕ 𝔞 = A ⊕ A`,
  -- so the pair of stabilizers is the single stabilizer of `A ⊕ A`, and `Γ₀(⊤, 1)` is the image
  -- of `Γ₀(⊤) = GL₂(A)`.
  have h := stabilizer_lattice_inf_stabilizer_lattice (⊤ : Ideal A)
    (isUnit_one (M := FractionalIdeal A⁰ K))
  rwa [coeIdeal_top, mul_one, inf_idem, ← map_GL2K0, GL2K0_top, ← MonoidHom.range_eq_map] at h

variable (𝔫) in
/-- **The integral elements of `Γ₀(𝔫, 𝔞)`**: an element of the image of `GL₂(A)` lies in
`Γ₀(𝔫, 𝔞)` exactly when it fixes the column submodules `A ⊕ 𝔞` and `A ⊕ 𝔞𝔫`, for every nonzero
fractional ideal `𝔞`. Unlike `TauCeti.Gamma0Component.stabilizer_lattice_inf_stabilizer_lattice`,
this needs no invertibility of `𝔞`, because the determinant condition comes from `GL₂(A)`. -/
theorem stabilizer_lattice_inf_stabilizer_lattice_inf_range (h𝔞 : 𝔞 ≠ 0) :
    MulAction.stabilizer (GL (Fin 2) K) (lattice 𝔞) ⊓
        MulAction.stabilizer (GL (Fin 2) K) (lattice (𝔞 * 𝔫 : FractionalIdeal A⁰ K)) ⊓
        (GeneralLinearGroup.map (algebraMap A K)).range =
      Gamma0Component 𝔫 𝔞 ⊓ (GeneralLinearGroup.map (algebraMap A K)).range := by
  refine le_antisymm (fun γ ⟨⟨hL, hM⟩, hγ⟩ ↦ ⟨?_, hγ⟩) (inf_le_inf_right _ fun γ hγ ↦
    ⟨MulAction.mem_stabilizer_iff.mpr (smul_lattice hγ),
      MulAction.mem_stabilizer_iff.mpr (smul_lattice_mul hγ)⟩)
  obtain ⟨-, h10, hL'⟩ := entries_of_smul_lattice_le (Submodule.mem_stabilizer_iff_smul_le.mp hL).1
  obtain ⟨g, rfl⟩ := hγ
  simp only [GeneralLinearGroup.map_apply] at h10 hL' ⊢
  refine mem_iff.mpr ⟨coe_mem_one _ _, coe_mem_one _ _, ?_, ?_, GeneralLinearGroup.det g, ?_⟩
  · exact (mem_inv_iff h𝔞).mpr fun y hy ↦ (hL' y hy).1
  · simpa only [GeneralLinearGroup.map_apply] using
      (entries_of_smul_lattice_le (Submodule.mem_stabilizer_iff_smul_le.mp hM).1).2.1
  · exact (congrArg Units.val (GeneralLinearGroup.map_det (algebraMap A K) g)).symm

end Gamma0Component

end TauCeti
