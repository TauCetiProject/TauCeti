/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Coordinate
public import TauCeti.Algebra.Lie.Oper.Slice
public import TauCeti.RingTheory.LaurentSeries.Substitution.Schwarzian
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Basis

/-!
# Changes of coordinate for opers

Let `(h, e, f)` be an `sl₂` triple in a Lie algebra `𝔤` over a field `K`, and suppose that `𝔤` is
the direct sum of the eigenspaces of `ad ρ`, for `ρ = h / 2`, at the integers. This forces `K` to
have characteristic zero. For the principal triple of a split semisimple Lie algebra, where `ρ` is
the half sum `ρ^∨` of the positive coroots, the hypothesis holds by
`TauCeti.isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast`. Only the comparison with
normal forms assumes that `𝔤` is finite-dimensional. Let `R` be a commutative `K`-algebra. This file
concerns the connections in Drinfeld–Sokolov normal form

`d/dX + f + q`, with `q ∈ R((X)) ⊗ ker (ad e)`,

on the punctured formal disc over `R`. For the principal triple they are the canonical
representatives of opers of the adjoint group. The file computes how `q` depends on the coordinate
of the disc. A formal coordinate `φ` carries `q` to

`q^φ = φ' (φ')^ρ (q(φ)) - (1/2) {φ, X} e`,

where `{φ, X}` is the Schwarzian (`IsSl2Triple.operCoordChange`). In terms of a family
`p i ∈ ker (ad e)` of eigenvectors of `ad ρ` with eigenvalues `d i`, the coordinates `u i` of
`q = ∑ u i ⊗ p i` transform by

`u i ↦ u i (φ) (φ') ^ (d i + 1)`,

as differentials of degree `d i + 1`, except that `(1/2) {φ, X}` is subtracted from the coordinate
of `e` (`IsSl2Triple.operCoordChange_sum_tmul`). That coordinate has degree `2`, and it transforms
as a projective connection.

These maps form a right action of the group `TauCeti.FormalCoordinate R` of formal coordinates, the
power series `u X + ⋯` with `u` a unit of `R`, on the elements `q ∈ R((X)) ⊗ ker (ad e)`
(`IsSl2Triple.operCoordChangeHom`). The action is natural in `R` and preserves the elements `q`
without a pole. It is the action by pullback of connections: the pullback of `d/dX + f + q` along
`φ`, rescaled by `(φ')^ρ`, has the normal form `d/dX + f + q^φ`
(`IsSl2Triple.normalForm_connectionCoordChange_eq_one_tmul_f_add_operCoordChange`). To first order,
along the vector field `a ∂_X`, the action is

`δ_a q = a q' + a' (q + [ρ, q]) - (1/2) a''' e`

(`IsSl2Triple.operLieDeriv`).

For `𝔤 = 𝔰𝔩₂` the centralizer of `e` is spanned by `e`, and these are the formulas of
`TauCeti.ProjectiveGeneralLinear.operCoordChange` and
`TauCeti.ProjectiveGeneralLinear.operLieDeriv`. The file concerns canonical representatives in the
Lie algebra. It uses the formula for the pullback of connections in `TauCeti.connectionCoordChange`,
and does not derive the factor `(φ')^ρ` from an algebraic group.

## Main definitions

* `IsSl2Triple.operCoordChange hρ φ`: the map `q ↦ q^φ`, a permutation of `R((X)) ⊗ 𝔤`.
* `IsSl2Triple.operCoordChangeHom hρ`: these maps as a right action of the group of formal
  coordinates on `R((X)) ⊗ ker (ad e)`.
* `IsSl2Triple.operCoordinatesChange hρ p φ`: the same action on the tuples of coordinates in a
  basis `p` of `ker (ad e)`, defined over every commutative `K`-algebra `R`.

## Main results

* `IsSl2Triple.operCoordChange_mul`: `q^(φ ∘ ψ) = (q^φ)^ψ`.
* `IsSl2Triple.operCoordChange_sum_tmul`: the formula in homogeneous coordinates, and
  `IsSl2Triple.operCoordChange_homothety_sum_tmul` for the coordinates `r X`.
* `IsSl2Triple.map_operCoordChange`: naturality in `R`.
* `IsSl2Triple.operCoordChange_mem_image_iff`: changes of coordinate preserve the representatives
  without a pole.
* `IsSl2Triple.normalForm_connectionCoordChange`: the normal form of the pullback of a connection
  depends only on the normal form of the connection.
* `IsSl2Triple.normalForm_connectionCoordChange_eq_one_tmul_f_add_operCoordChange` and
  `IsSl2Triple.exists_expGauge_expGauge_connectionCoordChange_eq_one_tmul_f_add_operCoordChange`:
  comparison with the pullback of connections.
* `IsSl2Triple.operCoordChange_infinitesimal_apply`: `q ↦ q + ε δ_a q` is the change of coordinate
  along `X + ε a`, `ε² = 0`.
* `IsSl2Triple.normalFormCoordinates_connectionCoordChange`: the Drinfeld–Sokolov coordinates of the
  pullback of a connection with coordinates `q` are `q^φ`.
* `IsSl2Triple.sliceConnection_operCoordinatesChange`,
  `IsSl2Triple.sum_operCoordinatesChange_tmul` and
  `IsSl2Triple.operCoordinatesChange_apply_of_mem_eigenspace`: comparison of the action on tuples
  with `IsSl2Triple.operCoordChange`, and the formula in homogeneous coordinates.
* `IsSl2Triple.operCoordinatesChange_add_C_mul`: `q ↦ q^φ` is an affine map on tuples.
* `IsSl2Triple.operCoordinatesChange_mul` and `IsSl2Triple.map_operCoordinatesChange`: the
  composition law and naturality for the action on tuples.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, equation (4.2-3), and §4.2.4.
-/

public section

open HahnSeries LieAlgebra PowerSeries TauCeti
open scoped LaurentSeries PowerSeries TensorProduct

-- The coefficientwise `K`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace IsSl2Triple

section Representatives

variable {K 𝔤 R : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [CommRing R] [Algebra K R]
  {h e f : 𝔤} (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))

/-! ### The action of formal coordinates -/

variable [Invertible (2 : R)]

/-- The change of coordinate `q ↦ φ' (φ')^ρ (q(φ)) - (1/2) {φ, X} e`, as a function. -/
private noncomputable def operSubst (φ : FormalCoordinate R) (q : R⸨X⸩ ⊗[K] 𝔤) : R⸨X⸩ ⊗[K] 𝔤 :=
  t.operPullback hρ (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom φ.derivativeUnit
    (relativeLaurentSeriesDerivation K R) q

private theorem operSubst_one (q : R⸨X⸩ ⊗[K] 𝔤) :
    t.operSubst hρ (1 : FormalCoordinate R) q = q := by
  rw [operSubst, FormalCoordinate.derivativeUnit_one, operPullback_one_right,
    map_substAlgEquivRestrictScalars_one]

private theorem operSubst_mul (φ ψ : FormalCoordinate R) (q : R⸨X⸩ ⊗[K] 𝔤) :
    t.operSubst hρ (φ * ψ) q = t.operSubst hρ ψ (t.operSubst hρ φ q) := by
  rw [operSubst, operSubst, operSubst, t.operPullback_operPullback hρ _ _
    fun b ↦ by
      simpa using ψ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K b,
    FormalCoordinate.derivativeUnit_mul, LaurentSeries.substAlgEquivRestrictScalars_comp]
  congr 2
  ext1
  simp

/-- **The change of coordinate of a canonical representative of an oper**,
`q ↦ q^φ = φ' (φ')^ρ (q(φ)) - (1/2) {φ, X} e`, where `ρ = h / 2`. This is `IsSl2Triple.operPullback`
for the substitution of `φ`. It is defined on all of `R((X)) ⊗ 𝔤` and preserves
`R((X)) ⊗ ker (ad e)` (`IsSl2Triple.operCoordChange_mem_ker_ad_e_iff`). Its inverse is the change of
coordinate along the compositional inverse of `φ` (`IsSl2Triple.operCoordChange_symm`). -/
noncomputable def operCoordChange (φ : FormalCoordinate R) : Equiv.Perm (R⸨X⸩ ⊗[K] 𝔤) where
  toFun := t.operSubst hρ φ
  invFun := t.operSubst hρ φ⁻¹
  left_inv q := by rw [← operSubst_mul, mul_inv_cancel, operSubst_one]
  right_inv q := by rw [← operSubst_mul, inv_mul_cancel, operSubst_one]

/-- The change of coordinate is the pullback along the substitution of `φ`. -/
theorem operCoordChange_apply (φ : FormalCoordinate R) (q : R⸨X⸩ ⊗[K] 𝔤) :
    t.operCoordChange hρ φ q =
      t.operPullback hρ (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom φ.derivativeUnit
        (relativeLaurentSeriesDerivation K R) q :=
  (rfl)

/-- The change of coordinate as a linear map minus the Schwarzian term. -/
theorem operCoordChange_eq_sub (φ : FormalCoordinate R) (q : R⸨X⸩ ⊗[K] 𝔤) :
    t.operCoordChange hρ φ q =
      (φ.derivativeUnit : R⸨X⸩) • gradedPullback hρ
          (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom φ.derivativeUnit q -
        (HahnSeries.C ⅟(2 : R) * φ.schwarzian) ⊗ₜ e := by
  rw [operCoordChange_apply, operPullback_def,
    FormalCoordinate.schwarzian_relativeLaurentSeriesDerivation, HahnSeries.invOf_ofNat,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

@[simp]
theorem operCoordChange_one : t.operCoordChange hρ (1 : FormalCoordinate R) = .refl _ :=
  Equiv.ext fun q ↦ by rw [operCoordChange_apply, ← operSubst, operSubst_one, Equiv.refl_apply]

/-- **Changes of coordinate compose contravariantly**: `q^(φ ∘ ψ) = (q^φ)^ψ`. -/
@[simp]
theorem operCoordChange_mul (φ ψ : FormalCoordinate R) :
    t.operCoordChange hρ (φ * ψ) = (t.operCoordChange hρ φ).trans (t.operCoordChange hρ ψ) :=
  Equiv.ext fun q ↦ by
    simpa only [Equiv.trans_apply, operCoordChange_apply, operSubst] using
      t.operSubst_mul hρ φ ψ q

@[simp]
theorem operCoordChange_symm (φ : FormalCoordinate R) :
    (t.operCoordChange hρ φ).symm = t.operCoordChange hρ φ⁻¹ :=
  Equiv.ext fun q ↦ by
    rw [Equiv.symm_apply_eq, ← Equiv.trans_apply, ← operCoordChange_mul, inv_mul_cancel,
      operCoordChange_one, Equiv.refl_apply]

/-- **The change of coordinate in homogeneous coordinates.** Let `p i` be eigenvectors of `ad ρ`
with eigenvalues `d i`. The coordinate `u i` of `p i` transforms as a differential of degree
`d i + 1`, up to the subtraction of `(1/2) {φ, X}` from the coordinate of `e`. -/
theorem operCoordChange_sum_tmul (φ : FormalCoordinate R) {ι : Type*} (s : Finset ι) {d : ι → ℤ}
    {p : ι → 𝔤} (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K))
    (u : ι → R⸨X⸩) : t.operCoordChange hρ φ (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s, LaurentSeries.substFormEquiv (d i + 1) φ (u i) ⊗ₜ p i -
        (HahnSeries.C ⅟(2 : R) * φ.schwarzian) ⊗ₜ e := by
  rw [operCoordChange_apply, operPullback_sum_tmul t hρ _ _ _ s hp,
    FormalCoordinate.schwarzian_relativeLaurentSeriesDerivation, HahnSeries.invOf_ofNat,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp [LaurentSeries.substFormEquiv_apply]

/-- For the coordinate `r X` the Schwarzian vanishes, and the coordinate `u i` is carried to
`r ^ (d i + 1) u i (r X)`. -/
theorem operCoordChange_homothety_sum_tmul (r : Rˣ) {ι : Type*} (s : Finset ι) {d : ι → ℤ}
    {p : ι → 𝔤} (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K))
    (u : ι → R⸨X⸩) :
    t.operCoordChange hρ (FormalCoordinate.homothety r) (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s,
        (HahnSeries.C ((r ^ (d i + 1) : Rˣ) : R) * LaurentSeries.rescale r (u i)) ⊗ₜ p i := by
  rw [operCoordChange_sum_tmul t hρ _ s hp, FormalCoordinate.schwarzian_homothety, mul_zero,
    TensorProduct.zero_tmul, sub_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LaurentSeries.substFormEquiv_apply, LaurentSeries.substAlgEquiv_homothety,
    FormalCoordinate.derivativeUnit_homothety, ← map_zpow, mul_comm, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- **Naturality of the change of coordinate in the coefficient ring.** -/
theorem map_operCoordChange {S : Type*} [CommRing S] [Algebra K S] [Invertible (2 : S)]
    (g : R →ₐ[K] S) (φ : FormalCoordinate R) (q : R⸨X⸩ ⊗[K] 𝔤) :
    ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id (t.operCoordChange hρ φ q) =
      t.operCoordChange hρ (FormalCoordinate.map (g : R →+* S) φ)
        (ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id q) := by
  rw [operCoordChange_apply, operCoordChange_apply, t.map_operPullback hρ
    (LaurentSeries.mapAlgHom_comp_substAlgEquivRestrictScalars g φ) _
    (relativeLaurentSeriesDerivation_mapAlgHom g), ← FormalCoordinate.map_derivativeUnit]
  congr 1
  ext1
  simp [← coe_mapAlgHom]

/-! ### Comparison with the pullback of connections -/

section Connection

variable [CharZero K] [FiniteDimensional K 𝔤]

omit [CharZero K] [FiniteDimensional K 𝔤] [Invertible (2 : R)] in
include t in
/-- Changes of coordinate preserve the connections `d/dX + a` such that `a - f` has nonnegative
weight. -/
theorem connectionCoordChange_sub_mem_layer_zero (φ : FormalCoordinate R) {a : R⸨X⸩ ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩) :
    connectionCoordChange hρ φ a - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩ := by
  rw [connectionCoordChange_apply]
  exact t.connectionPullback_sub_mem_layer_zero hρ _ _ _ ha

omit [Invertible (2 : R)] in
/-- **The normal form of a pullback** depends only on the normal form of the connection: a
connection `d/dX + a` and its normal form have pullbacks along `φ` with the same normal form. If
`a - f` does not have nonnegative weight, this holds because the normal form of `a` is `a` by
convention. -/
theorem normalForm_connectionCoordChange (φ : FormalCoordinate R) (a : R⸨X⸩ ⊗[K] 𝔤) :
    t.normalForm (relativeLaurentSeriesDerivation K R) (connectionCoordChange hρ φ a) =
      t.normalForm (relativeLaurentSeriesDerivation K R) (connectionCoordChange hρ φ
        (t.normalForm (relativeLaurentSeriesDerivation K R) a)) := by
  by_cases ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩
  swap
  · rw [t.normalForm_of_notMem _ ha]
  let _ : Invertible (2 : R⸨X⸩) :=
    (Invertible.map (algebraMap K R⸨X⸩) 2).copy _ (map_ofNat _ 2).symm
  have h := t.normalForm_connectionPullback_one_tmul_f_add hρ
    (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom φ.derivativeUnit
    (relativeLaurentSeriesDerivation K R)
    (t.normalForm_sub_mem_ker_ad_e (relativeLaurentSeriesDerivation K R) ha)
  rw [add_sub_cancel] at h
  rw [connectionCoordChange_apply, connectionCoordChange_apply, h]
  exact t.normalForm_connectionPullback hρ
    (by simpa using φ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K) ha

/-- **The normal form of the pullback of a canonical representative.** For
`q ∈ R((X)) ⊗ ker (ad e)`, the pullback of the connection `d/dX + f + q` along the coordinate `φ`,
rescaled by `(φ')^ρ`, has the Drinfeld–Sokolov normal form `d/dX + f + q^φ`. -/
theorem normalForm_connectionCoordChange_eq_one_tmul_f_add_operCoordChange (φ : FormalCoordinate R)
    {q : R⸨X⸩ ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⸨X⸩) :
    t.normalForm (relativeLaurentSeriesDerivation K R)
        (connectionCoordChange hρ φ (1 ⊗ₜ f + q)) =
      1 ⊗ₜ f + t.operCoordChange hρ φ q := by
  rw [connectionCoordChange_apply, operCoordChange_apply,
    normalForm_connectionPullback_one_tmul_f_add t hρ _ _ _ hq]

/-- **The change of coordinate and the pullback of connections.** Let `d/dX + a` be a connection
with `a - f` of nonnegative weight and normal form `d/dX + f + q`. Its pullback along the coordinate
`φ`, rescaled by `(φ')^ρ`, is carried to `d/dX + f + q^φ` by two successive gauge transformations by
exponentials of elements of weight at least `2`. -/
theorem exists_expGauge_expGauge_connectionCoordChange_eq_one_tmul_f_add_operCoordChange
    (φ : FormalCoordinate R) {a : R⸨X⸩ ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩) :
    ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⸨X⸩,
      ∃ y ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⸨X⸩,
        (Lie.Derivation.ofDerivation 𝔤 (relativeLaurentSeriesDerivation K R)).expGauge y
          ((Lie.Derivation.ofDerivation 𝔤 (relativeLaurentSeriesDerivation K R)).expGauge x
            (connectionCoordChange hρ φ a)) =
          1 ⊗ₜ f + t.operCoordChange hρ φ
            (t.normalForm (relativeLaurentSeriesDerivation K R) a - 1 ⊗ₜ f) := by
  rw [connectionCoordChange_apply, operCoordChange_apply]
  exact ⟨_, gradedPullback_mem_baseChange_layer hρ _ _ (t.normalFormGauge_mem_layer_two _ a), _,
    Submodule.smul_mem _ _
      (Submodule.tmul_mem_baseChange_of_mem 1 t.e_mem_ofEigenspaceAd_layer_two),
    t.expGauge_expGauge_connectionPullback hρ
      (fun b ↦ by
        simpa using φ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K b) ha⟩

end Connection

/-! ### The slice and its regular locus -/

private theorem operCoordChange_mem_ker_ad_e (φ : FormalCoordinate R) {q : R⸨X⸩ ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⸨X⸩) :
    t.operCoordChange hρ φ q ∈ (ad K 𝔤 e).ker.baseChange R⸨X⸩ := by
  rw [operCoordChange_apply]
  exact t.operPullback_mem_ker_ad_e hρ _ _ _ hq

/-- Changes of coordinate preserve the canonical representatives, those with
`q ∈ R((X)) ⊗ ker (ad e)`. -/
theorem operCoordChange_mem_ker_ad_e_iff {φ : FormalCoordinate R} {q : R⸨X⸩ ⊗[K] 𝔤} :
    t.operCoordChange hρ φ q ∈ (ad K 𝔤 e).ker.baseChange R⸨X⸩ ↔
      q ∈ (ad K 𝔤 e).ker.baseChange R⸨X⸩ := by
  refine ⟨fun hq ↦ ?_, t.operCoordChange_mem_ker_ad_e hρ φ⟩
  simpa [← operCoordChange_symm] using t.operCoordChange_mem_ker_ad_e hρ φ⁻¹ hq

/-- **The coordinate action on opers.** The changes of coordinate form a right action of the group
of formal coordinates on the canonical representatives `q ∈ R((X)) ⊗ ker (ad e)`, recorded as a
homomorphism to the opposite of the permutation group. -/
noncomputable def operCoordChangeHom :
    FormalCoordinate R →* (Equiv.Perm ((ad K 𝔤 e).ker.baseChange R⸨X⸩))ᵐᵒᵖ where
  toFun φ := .op ((t.operCoordChange hρ φ).subtypePerm fun _ ↦
    t.operCoordChange_mem_ker_ad_e_iff hρ)
  map_one' := MulOpposite.unop_injective <| Equiv.ext fun q ↦ Subtype.ext <| by
    simp only [MulOpposite.unop_op, Equiv.Perm.subtypePerm_apply, operCoordChange_one,
      Equiv.refl_apply, MulOpposite.unop_one, Equiv.Perm.one_apply]
  map_mul' φ ψ := MulOpposite.unop_injective <| Equiv.ext fun q ↦ Subtype.ext <| by
    simp only [MulOpposite.unop_op, Equiv.Perm.subtypePerm_apply, operCoordChange_mul,
      Equiv.trans_apply, MulOpposite.unop_mul, Equiv.Perm.mul_apply]

/-- The coordinate action is the change of coordinate `q ↦ q^φ`. -/
@[simp]
theorem coe_unop_operCoordChangeHom_apply (φ : FormalCoordinate R)
    (q : (ad K 𝔤 e).ker.baseChange R⸨X⸩) :
    (((t.operCoordChangeHom hρ φ).unop q : _) : R⸨X⸩ ⊗[K] 𝔤) = t.operCoordChange hρ φ q := by
  rw [operCoordChangeHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op,
    Equiv.Perm.subtypePerm_apply]

private theorem operCoordChange_mem_image (φ : FormalCoordinate R) {q : R⸨X⸩ ⊗[K] 𝔤}
    (hq : q ∈ ExtendScalars.map (ofPowerSeriesAlg ℤ K : R⟦X⟧ →ₐ[K] R⸨X⸩) LieHom.id ''
      ((ad K 𝔤 e).ker.baseChange R⟦X⟧ : Set (R⟦X⟧ ⊗[K] 𝔤))) :
    t.operCoordChange hρ φ q ∈
      ExtendScalars.map (ofPowerSeriesAlg ℤ K : R⟦X⟧ →ₐ[K] R⸨X⸩) LieHom.id ''
        ((ad K 𝔤 e).ker.baseChange R⟦X⟧ : Set (R⟦X⟧ ⊗[K] 𝔤)) := by
  obtain ⟨q, hq, rfl⟩ := hq
  let D : Derivation K R⟦X⟧ R⟦X⟧ := (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).restrictScalars K
  let u := φ.isUnit_derivative_toPowerSeries.unit
  -- The change of coordinate is defined over `R[[X]]`.
  refine ⟨t.operPullback hρ (φ.substAlgEquiv.toAlgHom.restrictScalars K) u D q,
    t.operPullback_mem_ker_ad_e hρ _ _ _ hq, ?_⟩
  have hu : Units.map ((ofPowerSeriesAlg ℤ K : R⟦X⟧ →ₐ[K] R⸨X⸩) : R⟦X⟧ →* R⸨X⸩) u =
      φ.derivativeUnit := Units.ext <| by
    rw [FormalCoordinate.val_derivativeUnit, ← PowerSeries.coe_derivative, Units.coe_map,
      MonoidHom.coe_ofClass, coe_ofPowerSeriesAlg, IsUnit.unit_spec]
  have hg : (ofPowerSeriesAlg ℤ K : R⟦X⟧ →ₐ[K] R⸨X⸩).comp
        (φ.substAlgEquiv.toAlgHom.restrictScalars K) =
      (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom.comp (ofPowerSeriesAlg ℤ K) :=
    AlgHom.ext fun p ↦ by
      simp [coe_ofPowerSeriesAlg, LaurentSeries.substAlgEquiv_coe]
  rw [operCoordChange_apply, ← hu]
  refine t.map_operPullback hρ hg u (fun p ↦ ?_) q
  rw [relativeLaurentSeriesDerivation_apply, coe_ofPowerSeriesAlg, ← PowerSeries.coe_derivative,
    Derivation.restrictScalars_apply]

/-- **Changes of coordinate preserve regular opers**: `q^φ` comes from `R[[X]] ⊗ ker (ad e)` exactly
when `q` does. So, for a canonical representative `q ∈ R((X)) ⊗ ker (ad e)`, `q^φ` has no pole
exactly when `q` has none. -/
theorem operCoordChange_mem_image_iff {φ : FormalCoordinate R} {q : R⸨X⸩ ⊗[K] 𝔤} :
    t.operCoordChange hρ φ q ∈
        ExtendScalars.map (ofPowerSeriesAlg ℤ K : R⟦X⟧ →ₐ[K] R⸨X⸩) LieHom.id ''
          ((ad K 𝔤 e).ker.baseChange R⟦X⟧ : Set (R⟦X⟧ ⊗[K] 𝔤)) ↔
      q ∈ ExtendScalars.map (ofPowerSeriesAlg ℤ K : R⟦X⟧ →ₐ[K] R⸨X⸩) LieHom.id ''
        ((ad K 𝔤 e).ker.baseChange R⟦X⟧ : Set (R⟦X⟧ ⊗[K] 𝔤)) := by
  refine ⟨fun hq ↦ ?_, t.operCoordChange_mem_image hρ φ⟩
  simpa only [← operCoordChange_symm, Equiv.symm_apply_apply] using
    t.operCoordChange_mem_image hρ φ⁻¹ hq

/-! ### The action of vector fields -/

/-- **The infinitesimal action in homogeneous coordinates.** The coordinate `u i` of an eigenvector
`p i` of `ad ρ` with eigenvalue `d i` is carried to `a (u i)' + (d i + 1) a' (u i)`, the Lie
derivative of a differential of degree `d i + 1`, and `(1/2) a'''` is subtracted from the coordinate
of `e`. -/
theorem operLieDeriv_laurentSeries_sum_tmul (a : R⸨X⸩) {ι : Type*} (s : Finset ι) {d : ι → ℤ}
    {p : ι → 𝔤} (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K))
    (u : ι → R⸨X⸩) :
    t.operLieDeriv (relativeLaurentSeriesDerivation K R) a (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s, LaurentSeries.lieDerivForm ((d i + 1 : ℤ) : R) a (u i) ⊗ₜ p i -
        (HahnSeries.C ⅟(2 : R) * (_root_.LaurentSeries.derivative R)^[3] a) ⊗ₜ e := by
  rw [operLieDeriv_sum_tmul t _ a s hp, HahnSeries.invOf_ofNat, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
  simp only [LaurentSeries.lieDerivForm_apply, map_intCast, relativeLaurentSeriesDerivation_apply,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]

/-- **The infinitesimal action is the first-order part of the change of coordinate**: along
`X + ε a`, `ε² = 0`, the change of coordinate is `q ↦ q + ε δ_a q`, where
`δ_a q = a q' + a' (q + [ρ, q]) - (1/2) a''' e` is `IsSl2Triple.operLieDeriv` for `d/dX`. -/
@[simp]
theorem operCoordChange_infinitesimal_apply {ε : R} (hε : ε ^ 2 = 0) {a : R⟦X⟧}
    (ha : ε * constantCoeff a = 0) (q : R⸨X⸩ ⊗[K] 𝔤) :
    t.operCoordChange hρ (FormalCoordinate.infinitesimal ε hε a ha) q =
      q + (HahnSeries.C ε : R⸨X⸩) •
        t.operLieDeriv (relativeLaurentSeriesDerivation K R) (a : R⸨X⸩) q := by
  have hD : relativeLaurentSeriesDerivation K R (HahnSeries.C ε) = 0 := by
    rw [relativeLaurentSeriesDerivation_apply, ← PowerSeries.coe_C, ← PowerSeries.coe_derivative]
    simp
  have hC : (HahnSeries.C ε : R⸨X⸩) ^ 2 = 0 := by rw [← map_pow, hε, map_zero]
  rw [operCoordChange_apply]
  exact t.operPullback_eq_add_smul_operLieDeriv hρ (a := (a : R⸨X⸩)) hC hD
    (fun b ↦ by
      simp [LaurentSeries.substAlgEquiv_infinitesimal_apply hε ha])
    (by rw [LaurentSeries.val_derivativeUnit_infinitesimal hε ha,
      relativeLaurentSeriesDerivation_apply]) q

end Representatives

/-! ### The action on the Drinfeld–Sokolov coordinates -/

section Coordinates

variable {K 𝔤 ν R S : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [Fintype ν] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {h e f : 𝔤} (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  (p : Module.Basis ν K (ad K 𝔤 e).ker)

/-- **The change of coordinate of the Drinfeld–Sokolov coordinates of an oper**: `q ↦ q^φ`, where
`q^φ` are the coordinates of the normal form of the pullback of `d/dX + f + ∑ j, q j ⊗ p j` along
the formal coordinate `φ`. In terms of `IsSl2Triple.operCoordChange` it is characterized by
`IsSl2Triple.sliceConnection_operCoordinatesChange`. -/
noncomputable def operCoordinatesChange (φ : FormalCoordinate R) (q : ν → R⸨X⸩) : ν → R⸨X⸩ :=
  t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p
    (connectionCoordChange hρ φ (sliceConnection f (fun j ↦ (p j : 𝔤)) q))

/-- The defining formula of the change of coordinate, by the normal form of the pullback. -/
theorem operCoordinatesChange_def (φ : FormalCoordinate R) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p φ q =
      t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p
        (connectionCoordChange hρ φ (sliceConnection f (fun j ↦ (p j : 𝔤)) q)) :=
  (rfl)

include t in
private theorem connectionCoordChange_sliceConnection_sub_mem (φ : FormalCoordinate R)
    (q : ν → R⸨X⸩) :
    connectionCoordChange hρ φ (sliceConnection f (fun j ↦ (p j : 𝔤)) q) - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩ :=
  t.connectionCoordChange_sub_mem_layer_zero hρ φ
    (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q)

/-- **The Drinfeld–Sokolov coordinates of a pullback** depend only on those of the connection: if
`d/dX + a` has coordinates `q`, where `a - f` has nonnegative weight, then its pullback along `φ`
has coordinates `q^φ`. -/
theorem normalFormCoordinates_connectionCoordChange (φ : FormalCoordinate R) {a : R⸨X⸩ ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩) :
    t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p
        (connectionCoordChange hρ φ a) =
      t.operCoordinatesChange hρ p φ
        (t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p a) := by
  -- Both sides are the coordinates of the pullback of the normal form of `d/dX + a`.
  refine t.normalFormCoordinates_eq _ p ?_
  rw [operCoordinatesChange_def, t.sliceConnection_normalFormCoordinates _ p
      (t.connectionCoordChange_sliceConnection_sub_mem hρ p φ _),
    t.sliceConnection_normalFormCoordinates _ p ha, ← t.normalForm_connectionCoordChange hρ φ a]

/-- **Comparison with the action on canonical representatives**: `f + ∑ j, (q^φ) j ⊗ p j` is
`f + Q^φ` for `Q = ∑ j, q j ⊗ p j`, where `Q^φ` is `IsSl2Triple.operCoordChange`. -/
theorem sliceConnection_operCoordinatesChange [Invertible (2 : R)] (φ : FormalCoordinate R)
    (q : ν → R⸨X⸩) :
    sliceConnection f (fun j ↦ (p j : 𝔤)) (t.operCoordinatesChange hρ p φ q) =
      1 ⊗ₜ f + t.operCoordChange hρ φ (∑ j, q j ⊗ₜ (p j : 𝔤)) := by
  rw [operCoordinatesChange_def, t.sliceConnection_normalFormCoordinates _ p
      (t.connectionCoordChange_sliceConnection_sub_mem hρ p φ _),
    sliceConnection_def, t.normalForm_connectionCoordChange_eq_one_tmul_f_add_operCoordChange hρ φ
      (sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (p j).property)]

/-- **Comparison with the action on canonical representatives**: the element with coordinates `q^φ`
is `IsSl2Triple.operCoordChange` of the element with coordinates `q`. -/
theorem sum_operCoordinatesChange_tmul [Invertible (2 : R)] (φ : FormalCoordinate R)
    (q : ν → R⸨X⸩) : ∑ j, t.operCoordinatesChange hρ p φ q j ⊗ₜ[K] (p j : 𝔤) =
      t.operCoordChange hρ φ (∑ j, q j ⊗ₜ[K] (p j : 𝔤)) := by
  simpa only [sliceConnection_def, add_right_inj] using
    t.sliceConnection_operCoordinatesChange hρ p φ q

/-- **The change of coordinate `q ↦ q^φ` is an affine map**, with linear part `w ↦ w^φ - 0^φ`, over
the constants. -/
theorem operCoordinatesChange_add_C_mul (φ : FormalCoordinate R) (q w : ν → R⸨X⸩) (c : R) :
    t.operCoordinatesChange hρ p φ (fun j ↦ q j + HahnSeries.C c * w j) = fun j ↦
      t.operCoordinatesChange hρ p φ q j + HahnSeries.C c *
        (t.operCoordinatesChange hρ p φ w j - t.operCoordinatesChange hρ p φ 0 j) := by
  let _ : Invertible (2 : R) :=
    invertibleTwoOfRingHom (algebraMap K R)
  have hc : (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom (HahnSeries.C c) =
      HahnSeries.C c := by
    simp
  refine p.sum_tmul_coe_injective (A := R⸨X⸩) ?_
  simp only [TensorProduct.add_tmul, Finset.sum_add_distrib, ← smul_eq_mul (_ : R⸨X⸩),
    ← TensorProduct.smul_tmul' (_ : R⸨X⸩), ← Finset.smul_sum, TensorProduct.sub_tmul,
    Finset.sum_sub_distrib, sum_operCoordinatesChange_tmul, operCoordChange_eq_sub, map_add,
    gradedPullback_smul, hc, map_zero, TensorProduct.zero_tmul, Pi.zero_apply,
    Finset.sum_const_zero]
  module

/-- **The action in homogeneous coordinates.** Suppose that `p j` is an eigenvector of `ad ρ` with
eigenvalue `d j`. Then `q j` transforms as a differential of degree `d j + 1`, up to the subtraction
of `(1/2) {φ, X}` times the `j`-th coordinate of `e`. -/
theorem operCoordinatesChange_apply_of_mem_eigenspace [Invertible (2 : R)] (φ : FormalCoordinate R)
    {d : ν → ℤ} (hd : ∀ j, (p j : 𝔤) ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d j : K))
    (q : ν → R⸨X⸩) (j : ν) :
    t.operCoordinatesChange hρ p φ q j = LaurentSeries.substFormEquiv (d j + 1) φ (q j) -
      p.repr ⟨e, by simp⟩ j • (HahnSeries.C ⅟(2 : R) * φ.schwarzian) := by
  suffices h : t.operCoordinatesChange hρ p φ q = fun j ↦
      LaurentSeries.substFormEquiv (d j + 1) φ (q j) -
        p.repr ⟨e, by simp⟩ j • (HahnSeries.C ⅟(2 : R) * φ.schwarzian) from congrFun h j
  refine sliceConnection_injective f p ?_
  beta_reduce
  rw [sliceConnection_operCoordinatesChange, t.operCoordChange_sum_tmul hρ φ _ fun j _ ↦ hd j]
  simp only [sliceConnection_def, TensorProduct.sub_tmul, Finset.sum_sub_distrib,
    TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
    ← p.eq_sum_repr_smul_of_mem (x := e) (by simp)]

@[simp]
theorem operCoordinatesChange_one (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p (1 : FormalCoordinate R) q = q := by
  rw [operCoordinatesChange_def, connectionCoordChange_one, Equiv.refl_apply,
    normalFormCoordinates_sliceConnection]

/-- **Changes of coordinate compose contravariantly**: `q^(φ ∘ ψ) = (q^φ)^ψ`. -/
@[simp]
theorem operCoordinatesChange_mul (φ ψ : FormalCoordinate R) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p (φ * ψ) q =
      t.operCoordinatesChange hρ p ψ (t.operCoordinatesChange hρ p φ q) := by
  rw [operCoordinatesChange_def, connectionCoordChange_mul, Equiv.trans_apply,
    t.normalFormCoordinates_connectionCoordChange hρ p ψ
      (t.connectionCoordChange_sliceConnection_sub_mem hρ p φ q),
    ← operCoordinatesChange_def]

@[simp]
theorem operCoordinatesChange_inv_apply_self (φ : FormalCoordinate R) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p φ⁻¹ (t.operCoordinatesChange hρ p φ q) = q := by
  rw [← operCoordinatesChange_mul, mul_inv_cancel, operCoordinatesChange_one]

@[simp]
theorem operCoordinatesChange_apply_inv_self (φ : FormalCoordinate R) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p φ (t.operCoordinatesChange hρ p φ⁻¹ q) = q := by
  rw [← operCoordinatesChange_mul, inv_mul_cancel, operCoordinatesChange_one]

/-- **Naturality of the change of coordinate in the coefficient ring.** -/
theorem map_operCoordinatesChange (g : R →ₐ[K] S) (φ : FormalCoordinate R) (q : ν → R⸨X⸩) (j : ν) :
    (t.operCoordinatesChange hρ p φ q j).map g =
      t.operCoordinatesChange hρ p (FormalCoordinate.map (g : R →+* S) φ)
        (fun j ↦ (q j).map g) j := by
  simp only [← HahnSeries.mapAlgHom_apply, operCoordinatesChange_def]
  rw [← congrFun (t.normalFormCoordinates_map p _ (relativeLaurentSeriesDerivation_mapAlgHom g)
      (t.connectionCoordChange_sliceConnection_sub_mem hρ p φ q)) j,
    map_connectionCoordChange, map_sliceConnection]

end Coordinates

end IsSl2Triple
