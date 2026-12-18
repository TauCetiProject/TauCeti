/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.LinearAlgebra.ExteriorPower.Kernel

/-!
# Similitudes of sesquilinear forms on exterior powers

A similitude of multiplier `ν` acts on the degree `l` Gram form with multiplier `ν ^ l`.
In top degree this gives the determinant norm identity for a form of regular volume.
The wedge pairing in complementary degrees scales by the determinant. Over a field the
exterior operator thus intertwines the two actions up to the factor `ν ^ l / det g`.

For a nondegenerate Hermitian space of dimension four, the exterior square commutes with
the operator giving the quaternionic action whenever `det g = ν ^ 2`. The determinant-cleared
identity works over commutative rings, including split quadratic algebras.

The homomorphism `LinearMap.exteriorPowerSimilitude` acts on the Gram form and keeps track
of the multiplier. In degree two its kernel is central in rank at least three. When the
multiplier group acts faithfully, the kernel on the rank-four locus `det g = ν ^ 2` consists
precisely of scalar actions by square roots of unity. These can include more than the two
signs over a split algebra.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*,
  §5.1 and §5.2, Proposition 5.6, equations (5.7)–(5.10).
-/

public section

open Module exteriorPower

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {σ : R →+* R} {k l : ℕ}

section Scaling

variable {S : Type*} [Monoid S] [DistribMulAction S R]

/-- Rescaling a sesquilinear form by `ν` scales its degree `n` Gram form by `ν ^ n`. -/
@[simp]
theorem sesqExteriorPower_smul [SMulCommClass R S R] (H : M →ₛₗ[σ] M →ₗ[R] R)
    (ν : S) (n : ℕ) :
    (ν • H).sesqExteriorPower n = ν ^ n • H.sesqExteriorPower n := by
  have : SMulCommClass S R R := SMulCommClass.symm ..
  have := IsScalarTower.of_commMonoid S R
  symm
  rw [eq_sesqExteriorPower_iff]
  intro v w
  simp only [LinearMap.smul_apply, sesqExteriorPower_ιMulti_ιMulti]
  have h : (Matrix.of fun i j ↦ ν • H (v i) (w j)) =
      ν • (Matrix.of fun i j ↦ H (v i) (w j)) := by ext; simp
  rw [h, Matrix.det_smul_of_tower, Fintype.card_fin]

/-- A linear map scaling the pairing by `ν` scales the induced Gram pairing by `ν ^ n`.
The map may be singular and the two forms may be degenerate. -/
theorem sesqExteriorPower_map_map_of_similitude [IsScalarTower S R R]
    {H : M →ₛₗ[σ] M →ₗ[R] R}
    {H' : N →ₛₗ[σ] N →ₗ[R] R} {f : M →ₗ[R] N} {ν : S}
    (hf : ∀ x y, H' (f x) (f y) = ν • H x y) (n : ℕ) (x y : ⋀[R]^n M) :
    H'.sesqExteriorPower n (exteriorPower.map n f x) (exteriorPower.map n f y) =
      ν ^ n • H.sesqExteriorPower n x y := by
  have : SMulCommClass R S R := SMulCommClass.symm ..
  rw [sesqExteriorPower_map_map (B := ν • H) hf, sesqExteriorPower_smul,
    LinearMap.smul_apply, LinearMap.smul_apply]

end Scaling

section Determinant

variable [Module.Free R M] {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}

/-- **Determinant norm identity** for a similitude of a form of regular volume.
In finite dimension over a field this requires precisely a nonzero Gram determinant. -/
theorem apply_det_mul_det_of_similitude (hvol : IsRightRegular (H.sesqVolume vol))
    {f : M →ₗ[R] M} {ν : R} (hf : ∀ x y, H (f x) (f y) = ν * H x y) :
    σ (LinearMap.det f) * LinearMap.det f = ν ^ finrank R M := by
  rw [mul_comm]
  apply hvol
  have h := sesqExteriorPower_map_map_of_similitude (ν := ν) hf (finrank R M)
    (vol.symm 1) (vol.symm 1)
  simpa only [sesqVolume_def, f.map_exteriorPower_finrank_eq_det_smul, LinearMap.smul_apply,
    LinearMap.id_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul, mul_assoc] using h

variable [Module.Finite R M] {hkl : k + l = finrank R M}
  {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M}

/-- **Equivariance of the exterior operator**, with the determinant cleared.
The multiplier occurs to the power of the input degree. -/
theorem IsExteriorStar.det_smul_map_similitude (hL : IsExteriorStar H vol hkl L)
    (g : M ≃ₗ[R] M) (ν : R) (hg : ∀ x y, H (g x) (g y) = ν * H x y) (x : ⋀[R]^l M) :
    LinearMap.det g.toLinearMap • L (exteriorPower.map l g.toLinearMap x) =
      ν ^ l • exteriorPower.map k g.toLinearMap (L x) := by
  -- Test against transformed vectors so that both pairings scale by known factors.
  refine (wedgePairing vol hkl).toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := exteriorPower.map_surjective (n := l) (f := g.toLinearMap) g.surjective y
  have hdet := LinearMap.congr_fun₂ (wedge_compr₂_compl₁₂_exteriorPower_map_eq_det_smul rfl hkl
    vol.toLinearMap g.toLinearMap) (L x) z
  simp only [compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul] at hdet
  simp only [toPerfPair_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hdet,
    isExteriorStar_iff.mp hL, sesqExteriorPower_map_map_of_similitude (ν := ν)
      (f := g.toLinearMap) hg]
  exact mul_left_comm _ _ _

/-- A similitude whose determinant equals the induced multiplier intertwines the two
exterior actions exactly. In middle degree its exterior action commutes with `L`. -/
theorem IsExteriorStar.map_similitude_of_det_eq (hL : IsExteriorStar H vol hkl L)
    (g : M ≃ₗ[R] M) {ν : R} (hg : ∀ x y, H (g x) (g y) = ν * H x y)
    (hd : LinearMap.det g.toLinearMap = ν ^ l) (x : ⋀[R]^l M) :
    L (exteriorPower.map l g.toLinearMap x) = exteriorPower.map k g.toLinearMap (L x) := by
  rw [← g.isUnit_det'.smul_left_cancel, hL.det_smul_map_similitude g ν hg, hd]

end Determinant

/-- **Equivariance under similitudes** (Ichino–Prasanna, equation (5.10) for `k = l = 2`).
The scalar is `ν ^ l / det g` for every sesquilinear form, without any symmetry assumption. -/
theorem IsExteriorStar.map_similitude {E U : Type*} [Field E] [AddCommGroup U] [Module E U]
    [FiniteDimensional E U] {σ : E →+* E} {H : U →ₛₗ[σ] U →ₗ[E] E}
    {vol : ⋀[E]^(finrank E U) U ≃ₗ[E] E} {hkl : k + l = finrank E U}
    {L : ⋀[E]^l U →ₛₗ[σ] ⋀[E]^k U} (hL : IsExteriorStar H vol hkl L)
    (g : U ≃ₗ[E] U) (ν : E) (hg : ∀ x y, H (g x) (g y) = ν * H x y) (x : ⋀[E]^l U) :
    L (exteriorPower.map l g.toLinearMap x) =
      (ν ^ l / LinearMap.det g.toLinearMap) • exteriorPower.map k g.toLinearMap (L x) := by
  rw [← g.isUnit_det'.smul_left_cancel, hL.det_smul_map_similitude g ν hg, smul_smul,
    mul_div_cancel₀ _ g.isUnit_det'.ne_zero]

section Group

variable (H : M →ₛₗ[σ] M →ₗ[R] R) (S : Type*) [CommMonoid S] [DistribMulAction S R]
  [IsScalarTower S R R]

/-- The exterior representation of the similitude group. The multiplier may come from
a smaller ring of scalars, as for a Hermitian form over a quadratic extension. -/
noncomputable def exteriorPowerSimilitude (n : ℕ) :
    H.similitudeGroup S →* (H.sesqExteriorPower n).similitudeGroup S where
  toFun g := ⟨(g.val.1.exteriorPower n, g.val.2 ^ n), by
    rw [mem_similitudeGroup_iff]
    intro x y
    simp only [← LinearEquiv.coe_toLinearMap, LinearEquiv.exteriorPower_toLinearMap]
    exact sesqExteriorPower_map_map_of_similitude (f := g.val.1.toLinearMap)
      (H.similitudeGroup_map_app S g) n x y⟩
  map_one' := Subtype.ext <| Prod.ext (LinearEquiv.exteriorPower_refl n) (one_pow n)
  map_mul' g h := Subtype.ext <| Prod.ext
    (h.val.1.exteriorPower_trans g.val.1 n) (mul_pow g.val.2 h.val.2 n)

/-- The induced similitude acts by the exterior power and raises the multiplier
to the corresponding power. -/
@[simp]
theorem coe_exteriorPowerSimilitude (n : ℕ) (g : H.similitudeGroup S) :
    (H.exteriorPowerSimilitude S n g).val = (g.val.1.exteriorPower n, g.val.2 ^ n) :=
  (rfl)

/-- In rank at least three the kernel on the exterior square consists of scalar actions
squaring to one whose multiplier also squares to one. Both conditions matter for the zero
form, where the multiplier is independent of the action. -/
theorem mem_ker_exteriorPowerSimilitude_two_iff {ι : Type*} (b : Basis ι R M)
    (hι : 3 ≤ ENat.card ι) (g : H.similitudeGroup S) :
    g ∈ (H.exteriorPowerSimilitude S 2).ker ↔
      (∃ c : R, c ^ 2 = 1 ∧ g.val.1.toLinearMap = c • LinearMap.id) ∧ g.val.2 ^ 2 = 1 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_exteriorPowerSimilitude, OneMemClass.coe_one,
    Prod.mk.injEq, Prod.fst_one, Prod.snd_one]
  rw [← LinearEquiv.toLinearMap_injective.eq_iff, LinearEquiv.exteriorPower_toLinearMap,
    LinearEquiv.one_eq_refl, LinearEquiv.refl_toLinearMap, b.exteriorPower_map_eq_id_iff hι]

/-- The exterior-square homomorphism has central kernel in rank at least three. -/
theorem ker_exteriorPowerSimilitude_two_le_center {ι : Type*} (b : Basis ι R M)
    (hι : 3 ≤ ENat.card ι) :
    (H.exteriorPowerSimilitude S 2).ker ≤ Subgroup.center (H.similitudeGroup S) := by
  intro g hg
  obtain ⟨⟨c, _, hc⟩, _⟩ := (H.mem_ker_exteriorPowerSimilitude_two_iff S b hι g).mp hg
  refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext (Prod.ext ?_ (mul_comm h.val.2 g.val.2))
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [Subgroup.coe_mul, Prod.fst_mul, mul_apply_eq_comp]
  simp only [← LinearEquiv.coe_toLinearMap, hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- On the locus `det g = ν ^ 2` in even rank at least four, the exterior-square kernel
consists exactly of scalar actions by square roots of unity. The determinant condition
makes the square of the multiplier automatic, even over rings with zero divisors. -/
theorem mem_ker_exteriorPowerSimilitude_two_iff_of_det_eq [Module.Free R M]
    [FaithfulSMul Sˣ R] (hr : 3 ≤ finrank R M) (heven : Even (finrank R M))
    (g : H.similitudeGroup S) (hd : LinearMap.det g.val.1.toLinearMap = g.val.2 ^ 2 • (1 : R)) :
    g ∈ (H.exteriorPowerSimilitude S 2).ker ↔
      ∃ c : R, c ^ 2 = 1 ∧ g.val.1.toLinearMap = c • LinearMap.id := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp at hr
  have := Module.finite_of_finrank_pos (R := R) (M := M) (by omega)
  have hι : 3 ≤ ENat.card (Fin (finrank R M)) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hr
  rw [H.mem_ker_exteriorPowerSimilitude_two_iff S (Module.finBasis R M) hι]
  refine and_iff_left_of_imp ?_
  rintro ⟨c, hc, hact⟩
  obtain ⟨n, hn⟩ := heven.two_dvd
  simp only [hact, LinearMap.det_smul, LinearMap.det_id, hn, pow_mul, hc, one_pow, mul_one] at hd
  exact eq_of_smul_eq_smul (α := R) fun x ↦ by rw [← smul_one_mul, ← hd, one_mul, one_smul]

end Group

end LinearMap
