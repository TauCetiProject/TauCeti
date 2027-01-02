/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Slice
public import TauCeti.Algebra.Lie.Filtration.Eigenvalue
public import TauCeti.Algebra.Lie.Sl2.Principal
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.AffineProjection
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Basis

/-!
# The Drinfeld–Sokolov normal form for the exponential gauge action

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero, with a base of
its root system, Borel subalgebra `𝔟 = H + 𝔫`, positive nilradical `𝔫`, and principal `sl₂` triple
`(2ρ^∨, e, f)`; here `f` may be any sum of nonzero negative simple root vectors
(`TauCeti.exists_mem_positiveNilradical_isSl2Triple_twoWeylVector_flip`). Let `B` be any commutative
`K`-algebra with a `K`-linear derivation `δ`, nonreduced algebras included. The **Drinfeld–Sokolov
normal form** says that every connection `δ + f + v` with `v ∈ B ⊗ 𝔟` is carried by the exponential
gauge transformation of exactly one `x ∈ B ⊗ 𝔫` to a connection `δ + f + q` with
`q ∈ B ⊗ ker (ad e)`
(`TauCeti.existsUnique_mem_positiveNilradical_expGauge_sub_mem_ker_ad_e`). So the connections
`δ + f + q` with `q` in the centralizer of `e` are canonical representatives. The cases of interest
are `B = R((t))` and `B = R[[t]]` with `δ = d/dt`, where these representatives are the canonical
forms used to describe opers of the adjoint group on the punctured formal disc and on the disc.

For `δ = 0` the gauge transformation is `exp (ad x)` (`LieDerivation.zero_expGauge`), and the
statement is Kostant's: every element of `f + 𝔟` is carried into the slice `f + ker (ad e)` by
`exp (ad x)` for exactly one `x ∈ 𝔫`.

The unique `x` is `IsSl2Triple.normalFormGauge`, and the representative `δ + f + q` itself is
`IsSl2Triple.normalForm`. Both are compatible with maps of differential algebras `B → B'`
(`IsSl2Triple.map_normalFormGauge`, `IsSl2Triple.map_normalForm`), in particular with every change
of the coefficient algebra `R` in `R((t))` or `R[[t]]`.

Gauge transformations appear here through their logarithms, as `LieDerivation.expGauge`. They are
identified with the points of a unipotent algebraic group in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.DrinfeldSokolov`.

Nothing in the argument is special to principal triples. For an arbitrary `sl₂` triple `(h, e, f)`
in a finite-dimensional Lie algebra, the same statement holds with `𝔟` and `𝔫` replaced by the sums
of the eigenspaces of `ad h` at the integers `≥ 0` and `≥ 2`
(`IsSl2Triple.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e`). By the graded form of the
decomposition `𝔤 = [f, 𝔤] ⊕ ker (ad e)`, bracketing with `f` takes the part of weight at least
`i + 2` onto a complement of `ker (ad e)` in the part of weight at least `i`, injectively for
`i = 0`; this is the hypothesis of the general slice theorem
`TauCeti.existsUnique_mem_baseChange_expGauge_sub_mem`.

## Main definitions

* `IsSl2Triple.normalFormGauge`: the element `x` whose exponential carries a connection to its
  normal form.
* `IsSl2Triple.normalForm`: the normal form of a connection.
* `TauCeti.sliceConnection`: the connection `f + ∑ j, q j ⊗ p j` with coefficients `q`, for vectors
  `f` and `p j` of any module.
* `IsSl2Triple.normalFormCoordinates`: the coefficients of the normal form of a connection in a
  basis of `ker (ad e)`.

## Main results

* `Lie.Derivation.ofDerivation_sliceConnection`: a derivation of the coefficients acts on the
  connections `f + ∑ j, q j ⊗ p j` through the coefficients `q`.
* `IsSl2Triple.ker_ad_e_le_layer_zero`: the centralizer of `e` has nonnegative weights.
* `IsSl2Triple.sliceConnection_sub_mem_layer_zero`: a connection `δ + a` in the slice has `a - f` of
  nonnegative weight.
* `IsSl2Triple.isNilpotent_ad_of_mem_baseChange_layer`: the elements of positive weight of `B ⊗ 𝔤`
  are `ad`-nilpotent, so their exponential gauge transformations are defined.
* `IsSl2Triple.expGauge_smul_one_tmul_e`: the exponential of `s e` removes the term `-s h` of a
  connection `δ + f + w - s h`, for `w ∈ B ⊗ ker (ad e)`.
* `IsSl2Triple.map_ad_f_layer_two_sup_ker_ad_e`, `IsSl2Triple.disjoint_map_ad_f_ker_ad_e` and
  `IsSl2Triple.map_ad_f_positiveNilradical_sup_ker_ad_e`: the slice decomposition, which for a
  principal triple reads `𝔟 = [f, 𝔫] ⊕ ker (ad e)`.
* `IsSl2Triple.eq_of_lie_f_eq`: bracketing with `f` is injective on positive weights.
* `IsSl2Triple.mem_baseChange_layer_add_two_of_lie_mem`: on positive weights, a lower bound `i`
  for the weight of `⁅y, f⁆` gives the lower bound `i + 2` for the weight of `y`.
* `IsSl2Triple.exists_mem_layer_inf_range_ad_e_add_lie_mem_ker_ad_e`: an element of weight at least
  `i` is carried into `ker (ad e)` by adding `⁅y, f⁆` for some `y ∈ [e, 𝔤]` of weight at least
  `i + 2`.
* `IsSl2Triple.mem_baseChange_layer_add_two_of_mem_range_ad_e_of_lie_mem`: on `B ⊗ [e, 𝔤]` the bound
  for the weight of `y` by that of `⁅y, f⁆` holds without the assumption that `y` has positive
  weight.
* `IsSl2Triple.exists_mem_baseChange_layer_inf_range_ad_e_add_mem_ker_ad_e`: `B ⊗ ker (ad e)` is
  transverse to the image of every operator which agrees with `x ↦ ⁅x, f⁆` up to terms which do not
  lower the weight.
* `IsSl2Triple.exists_add_lie_sub_sub_mem_ker_ad_e`: `B ⊗ ker (ad e)` is transverse to the image of
  `x ↦ ⁅x, f⁆ - δ x - c x`, for every derivation `δ` of `B` and every scalar `c`.
* `IsSl2Triple.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e`: the normal form for an
  arbitrary `sl₂` triple.
* `IsSl2Triple.existsUnique_mem_layer_two_expGauge_eq_sliceConnection` and
  `IsSl2Triple.existsUnique_mem_positiveNilradical_expGauge_eq_sliceConnection`: the normal form
  `δ + f + ∑ i, q i ⊗ p i` in coordinates for a basis `p` of `ker (ad e)`, with unique
  coefficients `q i`.
* `IsSl2Triple.eq_of_expGauge_sub_expGauge_mem_ker_ad_e`: two gauge transforms of a connection that
  agree modulo `B ⊗ ker (ad e)` come from the same element, so the action is free.
* `IsSl2Triple.eq_normalFormGauge`: the characterization of the gauge element.
* `IsSl2Triple.normalForm_eq_self_of_sub_mem_ker_ad_e` and `IsSl2Triple.normalForm_normalForm`: a
  connection in `δ + f + B ⊗ ker (ad e)` is its own normal form, so taking the normal form is
  idempotent.
* `IsSl2Triple.normalForm_expGauge`: gauge transformations by the exponentials of the elements of
  weight at least `2` do not change the normal form, and
  `IsSl2Triple.normalForm_eq_normalForm_iff_existsUnique`: connections with the same normal form are
  related by exactly one such transformation.
* `IsSl2Triple.map_normalFormGauge` and `IsSl2Triple.map_normalForm`: naturality in the differential
  algebra.
* `IsSl2Triple.extendScalars_map_normalFormGauge` and `IsSl2Triple.extendScalars_map_normalForm`:
  naturality in the differential algebra and in the Lie algebra.
* `IsSl2Triple.sliceConnection_normalFormCoordinates`, `IsSl2Triple.normalFormCoordinates_expGauge`
  and `IsSl2Triple.normalFormCoordinates_map`: the coordinates of a connection `δ + a`, where
  `a - f` has nonnegative weight, determine the normal form, are invariant under the gauge
  transformations by the exponentials of the elements of weight at least `2`, and are natural in the
  differential algebra.
* `TauCeti.baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero`: for the principal
  grading, `B ⊗ H` has nonnegative weights.
* `RootPairing.Base.mem_ofEigenspaceAd_twoWeylVector_flip_layer_two_of_mem_rootSpace`: for the
  principal grading, the root vectors of the positive roots have weight at least `2`.
* `TauCeti.existsUnique_mem_positiveNilradical_expGauge_sub_mem_ker_ad_e`: the Drinfeld–Sokolov
  normal form.
* `TauCeti.normalFormGauge_mem_positiveNilradical`,
  `TauCeti.normalForm_sub_mem_ker_ad_e_of_sub_mem_borelSubalgebra`,
  `TauCeti.eq_normalFormGauge_of_mem_positiveNilradical`,
  `TauCeti.map_normalFormGauge_of_sub_mem_borelSubalgebra` and
  `TauCeti.map_normalForm_of_sub_mem_borelSubalgebra`: the gauge element and the normal form for a
  principal triple, in terms of `𝔟` and `𝔫`.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4, Lemma 4.2.2.
* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404, for the case `δ = 0`.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct

/-! ### Connections in an affine slice -/

namespace TauCeti

section SliceConnection

variable {K V ν B : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype ν]
  [Semiring B] [Algebra K B]

/-- The element `f + ∑ j, q j ⊗ p j` of `B ⊗ V`, for a finite family `p` in a module `V` and
coefficients `q j ∈ B`. When `V` is a Lie algebra and `p` is a basis of `ker (ad e)` for an `sl₂`
triple `(h, e, f)`, the connections `δ + f + ∑ j, q j ⊗ p j` are the Drinfeld–Sokolov normal
forms. -/
noncomputable def sliceConnection (f : V) (p : ν → V) (q : ν → B) : B ⊗[K] V :=
  1 ⊗ₜ f + ∑ j, q j ⊗ₜ p j

theorem sliceConnection_def (f : V) (p : ν → V) (q : ν → B) :
    sliceConnection f p q = 1 ⊗ₜ[K] f + ∑ j, q j ⊗ₜ p j :=
  (rfl)

/-- The connections in the slice are natural in the coefficient algebra. Only linearity of `g` and
`g 1 = 1` are used, so `g` can be the linear map underlying a homomorphism of algebras. -/
@[simp]
theorem rTensor_sliceConnection {B' : Type*} [Semiring B'] [Algebra K B'] {g : B →ₗ[K] B'}
    (hg : g 1 = 1) (f : V) (p : ν → V) (q : ν → B) :
    g.rTensor V (sliceConnection f p q) = sliceConnection f p fun j ↦ g (q j) := by
  simp [sliceConnection, hg]

section Lie

variable {K 𝔤 ν : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤] [Fintype ν]
  {B B' : Type*} [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B']

/-- The connections in the slice of a Lie algebra are natural in the coefficient algebra, in terms
of the extension of Lie algebras. -/
@[simp]
theorem map_sliceConnection (g : B →ₐ[K] B') (f : 𝔤) (p : ν → 𝔤) (q : ν → B) :
    ExtendScalars.map g LieHom.id (sliceConnection f p q : B ⊗[K] 𝔤) =
      (sliceConnection f p fun j ↦ g (q j) : B' ⊗[K] 𝔤) := by
  rw [ExtendScalars.map_lieHomId_eq_rTensor, rTensor_sliceConnection (map_one g)]
  simp only [AlgHom.toLinearMap_apply]

/-- A derivation of the coefficients acts on the connections in the slice through the
coordinates. -/
theorem _root_.Lie.Derivation.ofDerivation_sliceConnection (D : Derivation K B B) (f : 𝔤)
    (p : ν → 𝔤) (q : ν → B) :
    Lie.Derivation.ofDerivation 𝔤 D (sliceConnection f p q) = ∑ j, D (q j) ⊗ₜ p j := by
  simp [sliceConnection, Lie.Derivation.ofDerivation_apply]

end Lie

/-- If `B` is flat over `K` and `p` is a basis of a submodule, the coefficients `q j ∈ B` are
determined by the element `f + ∑ j, q j ⊗ p j`. Addition in `B ⊗ V` has to be cancellative, as it is
if `B` is a ring. -/
theorem sliceConnection_injective [IsLeftCancelAdd (B ⊗[K] V)] [Module.Flat K B]
    {P : Submodule K V} (f : V) (p : Module.Basis ν K P) : Function.Injective
      fun q : ν → B ↦ (sliceConnection f (fun j ↦ (p j : V)) q : B ⊗[K] V) := by
  simp only [sliceConnection_def]
  exact (add_right_injective _).comp p.sum_tmul_coe_injective

variable {B : Type*} [Ring B] [Algebra K B]

/-- For a family `p` in a submodule `P`, the difference of `f + ∑ j, q j ⊗ p j` and `f` lies in the
scalar extension of `P`. -/
theorem sliceConnection_sub_mem_baseChange {P : Submodule K V} (f : V) {p : ν → V}
    (hp : ∀ j, p j ∈ P) (q : ν → B) : sliceConnection f p q - 1 ⊗ₜ[K] f ∈ P.baseChange B := by
  rw [sliceConnection_def, add_sub_cancel_left]
  exact Submodule.sum_tmul_mem_baseChange hp q

end SliceConnection

end TauCeti

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤}

/-- **The centralizer of the nilpositive element has nonnegative weights.** The kernel of `ad e`
lies in the sum of the eigenspaces of `ad h` at the nonnegative integers. -/
theorem ker_ad_e_le_layer_zero (t : IsSl2Triple h e f) :
    (ad K 𝔤 e).ker ≤ (LieFiltration.ofEigenspaceAd K h).layer 0 := by
  rw [ad_eq_toEnd, t.ker_toEnd_e_eq_iSup_inf_eigenspace, ← ad_eq_toEnd]
  refine iSup_le fun n ↦ inf_le_right.trans ?_
  simpa using LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer (R := K) h
    (Int.natCast_nonneg n)

/-- For a finite family `p` in the centralizer of `e`, the difference of `f + ∑ j, q j ⊗ p j` and
`f` has nonnegative weight. -/
theorem sliceConnection_sub_mem_layer_zero (t : IsSl2Triple h e f) {ν B : Type*} [Fintype ν]
    [CommRing B] [Algebra K B] {p : ν → 𝔤} (hp : ∀ j, p j ∈ (ad K 𝔤 e).ker) (q : ν → B) :
    sliceConnection f p q - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B :=
  sliceConnection_sub_mem_baseChange f (fun j ↦ t.ker_ad_e_le_layer_zero (hp j)) q

/-- The elements of positive weight of `B ⊗ 𝔤` are `ad`-nilpotent. -/
theorem isNilpotent_ad_of_mem_baseChange_layer (t : IsSl2Triple h e f) {B : Type*}
    [CommRing B] [Algebra K B] {i : ℤ} (hi : 0 < i) {x : B ⊗[K] 𝔤}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    IsNilpotent (ad K (B ⊗[K] 𝔤) x) := by
  obtain ⟨M, N, hM, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  exact (LieFiltration.ofEigenspaceAd K h).isNilpotent_ad_of_mem_baseChange_layer hi hx hM hN

/-- **Removing a multiple of `h` by a gauge transformation.** If `w` commutes with `1 ⊗ e`, then the
exponential of `s e` carries the connection `δ + f + w - s h` to `δ + f + w - (δ s - s ^ 2) e`. -/
theorem expGauge_smul_one_tmul_e (t : IsSl2Triple h e f) {B : Type*} [CommRing B] [Algebra K B]
    (δ : Derivation K B B) (s : B) {w : B ⊗[K] 𝔤}
    (hw : w ∈ (ad K 𝔤 e).ker.baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (s • 1 ⊗ₜ e) (1 ⊗ₜ f + w - s • 1 ⊗ₜ h) =
      1 ⊗ₜ f + w - (δ s - s ^ 2) • 1 ⊗ₜ e := by
  have hew : ⁅(1 : B) ⊗ₜ[K] e, w⁆ = 0 :=
    ExtendScalars.mem_baseChange_ker_toEnd_iff.1 (by rwa [← ad_eq_toEnd])
  have hc : ⁅w - s • 1 ⊗ₜ h, (1 : B) ⊗ₜ[K] e⁆ = (-(2 * s)) • 1 ⊗ₜ e := by
    rw [sub_lie, ← lie_skew, hew, smul_lie, ExtendScalars.bracket_tmul, one_mul, t.lie_h_e_nsmul,
      two_smul, TensorProduct.tmul_add]
    module
  rw [add_sub_assoc, δ.expGauge_smul_one_tmul (by rw [t.lie_e_f, t.lie_h_e_nsmul]) hc
    (t.isNilpotent_ad_of_mem_baseChange_layer two_pos (Submodule.smul_mem _ _
      (Submodule.tmul_mem_baseChange_of_mem 1 t.e_mem_ofEigenspaceAd_layer_two))), t.lie_e_f]
  module

/-- **Transversality of the slice, existence.** An element `b` of weight at least `i` becomes an
element of the centralizer of `e` after adding `⁅y, f⁆` for some `y` of weight at least `i + 2`. -/
theorem exists_mem_layer_add_lie_mem_ker_ad_e (t : IsSl2Triple h e f) {i : ℤ} {b : 𝔤}
    (hb : b ∈ (LieFiltration.ofEigenspaceAd K h).layer i) :
    ∃ y ∈ (LieFiltration.ofEigenspaceAd K h).layer (i + 2), b + ⁅y, f⁆ ∈ (ad K 𝔤 e).ker := by
  have hle : (LieFiltration.ofEigenspaceAd K h).layer i ≤
      ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).map (ad K 𝔤 f) ⊔ (ad K 𝔤 e).ker := by
    refine LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun j hj ↦ ?_
    -- The graded decomposition for the opposite triple `(-h, f, e)`.
    have hdecomp := t.symm.eigenspace_add_two_le_map_toEnd_e_sup_ker_toEnd_f (K := K) (M := 𝔤)
      (-((j + 2 : ℤ) : K))
    have hj' : -((j + 2 : ℤ) : K) + 2 = -(j : K) := by push_cast; ring
    simp only [← ad_eq_toEnd, map_neg, Module.End.eigenspace_neg, hj', neg_neg] at hdecomp
    exact hdecomp.trans (sup_le_sup (Submodule.map_mono
      (LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h (add_le_add_left hj 2))) inf_le_left)
  obtain ⟨_, ⟨y, hy, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 (hle hb)
  refine ⟨y, hy, ?_⟩
  rwa [ad_apply, ← lie_skew, add_right_comm, neg_add_cancel, zero_add]

/-- **The slice decomposition for an `sl₂` triple.** The part of weight at least `0` is the sum of
the image under `ad f` of the part of weight at least `2` and of the centralizer of `e`. The two
summands meet trivially by `IsSl2Triple.disjoint_map_ad_f_ker_ad_e`. -/
theorem map_ad_f_layer_two_sup_ker_ad_e (t : IsSl2Triple h e f) :
    ((LieFiltration.ofEigenspaceAd K h).layer 2).map (ad K 𝔤 f) ⊔ (ad K 𝔤 e).ker =
      (LieFiltration.ofEigenspaceAd K h).layer 0 := by
  refine le_antisymm (sup_le ?_ t.ker_ad_e_le_layer_zero) fun b hb ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩
    simpa only [ad_apply, neg_add_cancel] using
      (LieFiltration.ofEigenspaceAd K h).lie_mem t.f_mem_ofEigenspaceAd_layer_neg_two hy
  · obtain ⟨y, hy, hby⟩ := t.exists_mem_layer_add_lie_mem_ker_ad_e hb
    rw [zero_add] at hy
    refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, _, hby, ?_⟩
    rw [ad_apply, ← lie_skew y f, add_comm, neg_add_cancel_right]

/-- The image under `ad f` of any subspace meets the centralizer of `e` trivially. -/
theorem disjoint_map_ad_f_ker_ad_e (t : IsSl2Triple h e f) (p : Submodule K 𝔤) :
    Disjoint (p.map (ad K 𝔤 f)) (ad K 𝔤 e).ker :=
  t.symm.isCompl_range_ad_e_ker_ad_f.disjoint.mono_left LinearMap.map_le_range

/-- **Transversality of the slice, existence in `[e, 𝔤]`.** In
`IsSl2Triple.exists_mem_layer_add_lie_mem_ker_ad_e` the element `y` can be chosen in `[e, 𝔤]`. -/
theorem exists_mem_layer_inf_range_ad_e_add_lie_mem_ker_ad_e (t : IsSl2Triple h e f) {i : ℤ}
    {b : 𝔤} (hb : b ∈ (LieFiltration.ofEigenspaceAd K h).layer i) :
    ∃ y ∈ (LieFiltration.ofEigenspaceAd K h).layer (i + 2) ⊓ (ad K 𝔤 e).range,
      b + ⁅y, f⁆ ∈ (ad K 𝔤 e).ker := by
  obtain ⟨y, hy, hby⟩ := t.exists_mem_layer_add_lie_mem_ker_ad_e hb
  -- Split off the part of `y` in the centralizer of `f`.
  obtain ⟨y', hy', z, hz, rfl⟩ :=
    Submodule.mem_sup.1 (t.ofEigenspaceAd_layer_le_inf_range_ad_e_sup_ker_ad_f _ hy)
  rw [LinearMap.mem_ker, ad_apply] at hz
  exact ⟨y', hy', by rwa [add_lie, ← lie_skew z f, hz, neg_zero, add_zero] at hby⟩

/-- **A lower bound for the weight of `⁅y, f⁆` gives one for `y`, on `[e, 𝔤]`.** If
`y ∈ B ⊗ [e, 𝔤]` and `⁅y, f⁆` has weight at least `i`, then `y` has weight at least `i + 2`. -/
theorem mem_baseChange_layer_add_two_of_mem_range_ad_e_of_lie_mem (t : IsSl2Triple h e f)
    {B : Type*} [CommRing B] [Algebra K B] {i : ℤ} {y : B ⊗[K] 𝔤}
    (hy : y ∈ (ad K 𝔤 e).range.baseChange B)
    (hyf : ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    y ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).baseChange B := by
  -- Correct `⁅y, f⁆` into the centralizer of `e` by some `z ∈ B ⊗ [e, 𝔤]` of weight `≥ i + 2`.
  obtain ⟨z, hz, hyz⟩ := Submodule.exists_mem_baseChange_add_lie_mem
    (fun _ ↦ t.exists_mem_layer_inf_range_ad_e_add_lie_mem_ker_ad_e) hyf
  rw [← add_lie] at hyz
  rw [eq_neg_of_add_eq_zero_left (Submodule.eq_zero_of_mem_baseChange_of_lie_mem
    (fun _ ↦ t.eq_zero_of_mem_range_ad_e_of_lie_mem_ker_ad_e)
    (add_mem hy (Submodule.baseChange_mono B inf_le_right hz)) hyz)]
  exact neg_mem (Submodule.baseChange_mono B inf_le_left hz)

/-- **Transversality of the slice for operators with leading term `⁅·, f⁆`.** Let `T` be an additive
map on `B ⊗ 𝔤` such that `T x - ⁅x, f⁆` has weight at least `i` whenever `x` has. Every `y` of
weight at least `i` becomes an element of `B ⊗ ker (ad e)` after adding `T x` for some `x` in
`B ⊗ [e, 𝔤]` of weight at least `i + 2`. -/
theorem exists_mem_baseChange_layer_inf_range_ad_e_add_mem_ker_ad_e (t : IsSl2Triple h e f)
    {B : Type*} [CommRing B] [Algebra K B] (T : B ⊗[K] 𝔤 →+ B ⊗[K] 𝔤)
    (hT : ∀ i, ∀ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B,
      T x - ⁅x, (1 : B) ⊗ₜ[K] f⁆ ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B)
    {i : ℤ} {y : B ⊗[K] 𝔤}
    (hy : y ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2) ⊓ (ad K 𝔤 e).range).baseChange B,
      y + T x ∈ (ad K 𝔤 e).ker.baseChange B := by
  obtain ⟨-, N, -, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  -- Solving for `⁅x, f⁆` instead of `T x` leaves an error of larger weight, so the weight can be
  -- raised to `N`.
  suffices key : ∀ (m : ℕ) (i : ℤ), N ≤ i + m →
      ∀ y ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B,
        ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2) ⊓ (ad K 𝔤 e).range).baseChange B,
          y + T x ∈ (ad K 𝔤 e).ker.baseChange B from
    key (N - i).toNat i (by omega) y hy
  intro m
  induction m with
  | zero =>
    intro i hi y hy
    have hbot := (LieFiltration.ofEigenspaceAd K h).antitone (by simpa using hi)
    rw [hN, le_bot_iff] at hbot
    rw [hbot, Submodule.baseChange_bot, Submodule.mem_bot] at hy
    exact ⟨0, zero_mem _, by rw [hy, map_zero, zero_add]; exact zero_mem _⟩
  | succ m ih =>
    intro i hi y hy
    obtain ⟨x, hx, hxy⟩ := Submodule.exists_mem_baseChange_add_lie_mem
      (fun _ ↦ t.exists_mem_layer_inf_range_ad_e_add_lie_mem_ker_ad_e) hy
    obtain ⟨z, hz, hxz⟩ := ih (i + 2) (by push_cast at hi; omega) _
      (hT _ x (Submodule.baseChange_mono B inf_le_left hx))
    refine ⟨x + z, add_mem hx (Submodule.baseChange_mono B (inf_le_inf_right _
      (LieFiltration.antitone _ (by omega))) hz), ?_⟩
    convert add_mem hxy hxz using 1
    rw [map_add]
    abel

/-- **Transversality of the slice for differential operators.** Let `δ` be a derivation of a
commutative `K`-algebra `B`, and let `c ∈ B`. Every element of `B ⊗ 𝔤` becomes an element of
`B ⊗ ker (ad e)` after adding `⁅x, f⁆ - δ x - c x` for some `x`. The operator `δ + c` preserves the
weights and `x ↦ ⁅x, f⁆` lowers them, so `δ + c` does not affect the solvability. -/
theorem exists_add_lie_sub_sub_mem_ker_ad_e (t : IsSl2Triple h e f) {B : Type*} [CommRing B]
    [Algebra K B] (δ : Derivation K B B) (c : B) (y : B ⊗[K] 𝔤) :
    ∃ x : B ⊗[K] 𝔤, y + ⁅x, (1 : B) ⊗ₜ[K] f⁆ - Lie.Derivation.ofDerivation 𝔤 δ x - c • x ∈
      (ad K 𝔤 e).ker.baseChange B := by
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  let T : B ⊗[K] 𝔤 →+ B ⊗[K] 𝔤 := AddMonoidHom.mk'
    (fun x ↦ ⁅x, (1 : B) ⊗ₜ[K] f⁆ - Lie.Derivation.ofDerivation 𝔤 δ x - c • x)
    fun x y ↦ by rw [add_lie, map_add, smul_add]; abel
  obtain ⟨x, -, hx⟩ := t.exists_mem_baseChange_layer_inf_range_ad_e_add_mem_ker_ad_e T
    (fun i x hx ↦ by
      convert neg_mem (add_mem (Lie.Derivation.ofDerivation_mem_baseChange δ hx)
        (Submodule.smul_mem _ c hx)) using 1
      simp only [T, AddMonoidHom.mk'_apply]
      abel)
    (i := M) (y := y) (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top)
  refine ⟨x, ?_⟩
  simpa only [T, AddMonoidHom.mk'_apply, add_sub_assoc] using hx

/-- **Transversality of the slice, uniqueness.** An element `y` of positive weight vanishes if
`⁅y, f⁆` lies in the centralizer of `e`. -/
theorem eq_zero_of_mem_layer_one_of_lie_mem_ker_ad_e (t : IsSl2Triple h e f) {y : 𝔤}
    (hy : y ∈ (LieFiltration.ofEigenspaceAd K h).layer 1) (hyf : ⁅y, f⁆ ∈ (ad K 𝔤 e).ker) :
    y = 0 :=
  t.eq_zero_of_mem_range_ad_e_of_lie_mem_ker_ad_e (t.ofEigenspaceAd_layer_one_le_range_ad_e hy) hyf

/-- **Bracketing with `f` is injective on positive weights.** -/
theorem eq_of_lie_f_eq (t : IsSl2Triple h e f) {x y : 𝔤}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 1)
    (hy : y ∈ (LieFiltration.ofEigenspaceAd K h).layer 1) (hxy : ⁅x, f⁆ = ⁅y, f⁆) : x = y :=
  sub_eq_zero.1 <| t.eq_zero_of_mem_layer_one_of_lie_mem_ker_ad_e (sub_mem hx hy) <| by
    rw [sub_lie, hxy, sub_self]
    exact zero_mem _

/-- **A lower bound for the weight of `⁅y, f⁆` gives one for `y`, on positive weights.** If
`y ∈ B ⊗ 𝔤` has positive weight and `⁅y, f⁆` has weight at least `i`, then `y` has weight at least
`i + 2`. -/
theorem mem_baseChange_layer_add_two_of_lie_mem (t : IsSl2Triple h e f) {B : Type*} [CommRing B]
    [Algebra K B] {i : ℤ} {y : B ⊗[K] 𝔤}
    (hy : y ∈ ((LieFiltration.ofEigenspaceAd K h).layer 1).baseChange B)
    (hyf : ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    y ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).baseChange B :=
  t.mem_baseChange_layer_add_two_of_mem_range_ad_e_of_lie_mem
    (Submodule.baseChange_mono B t.ofEigenspaceAd_layer_one_le_range_ad_e hy) hyf

/-- **The Drinfeld–Sokolov normal form for an arbitrary `sl₂` triple.** Let `(h, e, f)` be an `sl₂`
triple in a finite-dimensional Lie algebra `𝔤` over a field of characteristic zero, and let `δ` be a
derivation of a commutative `K`-algebra `B`. Every connection `δ + a` with `a - f` of nonnegative
weight is carried into `δ + f + B ⊗ ker (ad e)` by the exponential gauge transformation of exactly
one `x` of weight at least `2`. -/
theorem existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e (t : IsSl2Triple h e f) {B : Type*}
    [CommRing B] [Algebra K B] (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ∃! x, x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ∧
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f ∈ (ad K 𝔤 e).ker.baseChange B := by
  obtain ⟨M, N, hM, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  exact existsUnique_mem_baseChange_expGauge_sub_mem hM hN t.f_mem_ofEigenspaceAd_layer_neg_two
    (fun i _ b hb ↦ t.exists_mem_layer_add_lie_mem_ker_ad_e hb)
    (fun y hy ↦ t.eq_zero_of_mem_layer_one_of_lie_mem_ker_ad_e
      (LieFiltration.antitone _ one_le_two hy)) δ ha

/-- **Coordinates of the Drinfeld–Sokolov normal form.** Let `p` be a basis of `ker (ad e)`. For
every connection `δ + a` with `a - f` of nonnegative weight there are exactly one `x` of weight at
least `2` and one family `q` of elements of `B` such that the exponential gauge transformation of
`x` carries `δ + a` to `δ + f + ∑ i, q i ⊗ p i`. -/
theorem existsUnique_mem_layer_two_expGauge_eq_sliceConnection (t : IsSl2Triple h e f) {B : Type*}
    [CommRing B] [Algebra K B] (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)
    {ι : Type*} [Fintype ι] (p : Module.Basis ι K (ad K 𝔤 e).ker) :
    ∃! xq : (B ⊗[K] 𝔤) × (ι → B),
      xq.1 ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ∧
        (Lie.Derivation.ofDerivation 𝔤 δ).expGauge xq.1 a =
          sliceConnection f (fun i ↦ (p i : 𝔤)) xq.2 := by
  simp only [sliceConnection_def]
  obtain ⟨x, ⟨hx, hxa⟩, huniq⟩ := t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha
  obtain ⟨q, hq, hquniq⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p hxa
  refine ⟨(x, q), ⟨hx, eq_add_of_sub_eq' hq⟩, ?_⟩
  rintro ⟨x', q'⟩ ⟨hx', hq'⟩
  have hq'' := sub_eq_of_eq_add' hq'
  obtain rfl : x' = x := huniq x' ⟨hx', hq'' ▸ sum_mem fun i _ ↦
    Submodule.tmul_mem_baseChange_of_mem _ (p i).property⟩
  exact Prod.ext rfl (hquniq q' hq'')

/-- **Gauge transforms that agree modulo the centralizer of `e`.** Let `a - f` have nonnegative
weight, and let `x` and `y` have weight at least `2`. If the gauge transforms of `δ + a` by `exp x`
and `exp y` differ by an element of `B ⊗ ker (ad e)`, then `x = y`. In particular `exp x` fixes
`δ + a` only if `x = 0`. -/
theorem eq_of_expGauge_sub_expGauge_mem_ker_ad_e (t : IsSl2Triple h e f) {B : Type*}
    [CommRing B] [Algebra K B] (δ : Derivation K B B) {a x y : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B)
    (hy : y ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B)
    (hxy : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a -
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge y a ∈ (ad K 𝔤 e).ker.baseChange B) :
    x = y := by
  obtain ⟨M, N, hM, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  exact eq_of_expGauge_sub_expGauge_mem_baseChange hM hN t.f_mem_ofEigenspaceAd_layer_neg_two
    (fun i _ b hb ↦ t.exists_mem_layer_add_lie_mem_ker_ad_e hb)
    (fun y hy ↦ t.eq_zero_of_mem_layer_one_of_lie_mem_ker_ad_e
      (LieFiltration.antitone _ one_le_two hy)) δ ha hx hy hxy

/-! ### The gauge element and the normal form -/

section NormalForm

variable {B : Type*} [CommRing B] [Algebra K B]

open Classical in
/-- **The gauge element of the Drinfeld–Sokolov normal form.** For a connection `δ + a` with `a - f`
of nonnegative weight, this is the unique `x` of weight at least `2` whose exponential gauge
transformation carries `δ + a` into `δ + f + B ⊗ ker (ad e)`. For all other `a` it takes the junk
value `0` (`IsSl2Triple.normalFormGauge_of_notMem`). -/
noncomputable def normalFormGauge (t : IsSl2Triple h e f) (δ : Derivation K B B) (a : B ⊗[K] 𝔤) :
    B ⊗[K] 𝔤 :=
  if ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B then
    (t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha).exists.choose
  else 0

/-- **The Drinfeld–Sokolov normal form of a connection.** The connection `δ + t.normalForm δ a` is
the gauge transform of `δ + a` by the exponential of `t.normalFormGauge δ a`. If `a - f` does not
have nonnegative weight, then this is the junk value `a` (`IsSl2Triple.normalForm_of_notMem`). -/
noncomputable def normalForm (t : IsSl2Triple h e f) (δ : Derivation K B B) (a : B ⊗[K] 𝔤) :
    B ⊗[K] 𝔤 :=
  (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (t.normalFormGauge δ a) a

/-- The normal form is the gauge transform by the exponential of the gauge element. -/
theorem normalForm_def (t : IsSl2Triple h e f) (δ : Derivation K B B) (a : B ⊗[K] 𝔤) :
    t.normalForm δ a = (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (t.normalFormGauge δ a) a :=
  (rfl)

/-- If `a - f` does not have nonnegative weight, then the gauge element is `0`. -/
theorem normalFormGauge_of_notMem (t : IsSl2Triple h e f) (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∉ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalFormGauge δ a = 0 := by
  rw [normalFormGauge, dite_eq_right ha]

/-- If `a - f` does not have nonnegative weight, then the normal form of `a` is `a`. -/
theorem normalForm_of_notMem (t : IsSl2Triple h e f) (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∉ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalForm δ a = a := by
  rw [normalForm_def, t.normalFormGauge_of_notMem δ ha, LieDerivation.expGauge_zero_left]

/-- The gauge element has weight at least `2`. -/
theorem normalFormGauge_mem_layer_two (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (a : B ⊗[K] 𝔤) :
    t.normalFormGauge δ a ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B := by
  rw [normalFormGauge]
  split_ifs with ha
  · exact (t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha).exists.choose_spec.1
  · exact zero_mem _

/-- The normal form of a connection `δ + a` with `a - f` of nonnegative weight lies in
`δ + f + B ⊗ ker (ad e)`. -/
theorem normalForm_sub_mem_ker_ad_e (t : IsSl2Triple h e f) (δ : Derivation K B B)
    {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalForm δ a - 1 ⊗ₜ f ∈ (ad K 𝔤 e).ker.baseChange B := by
  rw [normalForm, normalFormGauge, dite_eq_left ha]
  exact (t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha).exists.choose_spec.2

/-- **Characterization of the gauge element.** An element `x` of weight at least `2` whose
exponential carries `δ + a` into `δ + f + B ⊗ ker (ad e)` is the gauge element of `a`. -/
theorem eq_normalFormGauge (t : IsSl2Triple h e f) (δ : Derivation K B B) {a x : B ⊗[K] 𝔤}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B)
    (hxa : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f ∈
      (ad K 𝔤 e).ker.baseChange B) :
    x = t.normalFormGauge δ a := by
  have ha := (expGauge_sub_mem_baseChange_layer_zero_iff zero_le_two
    t.f_mem_ofEigenspaceAd_layer_neg_two δ hx).1
    (Submodule.baseChange_mono B t.ker_ad_e_le_layer_zero hxa)
  exact (t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha).unique ⟨hx, hxa⟩
    ⟨t.normalFormGauge_mem_layer_two δ a, t.normalForm_sub_mem_ker_ad_e δ ha⟩

/-- The gauge element of a connection that already lies in `δ + f + B ⊗ ker (ad e)` is `0`. -/
@[simp]
theorem normalFormGauge_eq_zero_of_sub_mem_ker_ad_e (t : IsSl2Triple h e f) (δ : Derivation K B B)
    {a : B ⊗[K] 𝔤} (ha : a - 1 ⊗ₜ f ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.normalFormGauge δ a = 0 :=
  (t.eq_normalFormGauge δ (zero_mem _) (by rwa [LieDerivation.expGauge_zero_left])).symm

/-- A connection that already lies in `δ + f + B ⊗ ker (ad e)` is its own normal form. -/
@[simp]
theorem normalForm_eq_self_of_sub_mem_ker_ad_e (t : IsSl2Triple h e f) (δ : Derivation K B B)
    {a : B ⊗[K] 𝔤} (ha : a - 1 ⊗ₜ f ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.normalForm δ a = a := by
  rw [normalForm_def, t.normalFormGauge_eq_zero_of_sub_mem_ker_ad_e δ ha,
    LieDerivation.expGauge_zero_left]

/-- For `i > 0`, the composite of two gauge transformations by exponentials of elements of weight at
least `i` is the gauge transformation by the exponential of a third one. -/
theorem exists_mem_layer_expGauge_eq_expGauge_expGauge (t : IsSl2Triple h e f)
    (δ : Derivation K B B) {i : ℤ} (hi : 0 < i) {x y : B ⊗[K] 𝔤}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B)
    (hy : y ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    ∃ z ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B, ∀ a,
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge z a =
        (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x
          ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge y a) := by
  obtain ⟨M, N, hM, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  rw [← LieFiltration.baseChange_layer] at hx hy ⊢
  obtain ⟨z, hz, -, hzc⟩ :=
    (Lie.Derivation.ofDerivation 𝔤 δ).exists_mem_layer_expGauge_eq_expGauge_expGauge
      (LieFiltration.baseChange_layer_eq_top B _ hM) (LieFiltration.baseChange_layer_eq_bot B _ hN)
      hi hx hy
  exact ⟨z, hz, hzc⟩

/-- **Invariance of the normal form.** For a connection `δ + a` with `a - f` of nonnegative weight,
the gauge transformation by `exp x`, for `x` of weight at least `2`, does not change the normal
form. -/
theorem normalForm_expGauge (t : IsSl2Triple h e f) (δ : Derivation K B B) {a x : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B) :
    t.normalForm δ ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a) = t.normalForm δ a := by
  -- `exp z` undoes `exp x` and then carries `δ + a` to its normal form.
  obtain ⟨z, hz, hzc⟩ := t.exists_mem_layer_expGauge_eq_expGauge_expGauge δ two_pos
    (t.normalFormGauge_mem_layer_two δ a) (neg_mem hx)
  have hza := hzc ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a)
  rw [LieDerivation.expGauge_neg_expGauge, ← normalForm_def] at hza
  rw [normalForm_def, ← t.eq_normalFormGauge δ hz (by
    rw [hza]; exact t.normalForm_sub_mem_ker_ad_e δ ha), hza]

/-- **The normal form classifies gauge equivalence classes.** Let `a - f` have nonnegative weight.
The connections `δ + a` and `δ + a'` have the same normal form exactly when `δ + a'` is the gauge
transform of `δ + a` by the exponential of an element of weight at least `2`. That element is then
unique. -/
theorem normalForm_eq_normalForm_iff_existsUnique (t : IsSl2Triple h e f) (δ : Derivation K B B)
    {a a' : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalForm δ a = t.normalForm δ a' ↔
      ∃! x, x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ∧
        (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a = a' := by
  refine ⟨fun h ↦ ?_, fun ⟨x, ⟨hx, hxa⟩, _⟩ ↦ hxa ▸ (t.normalForm_expGauge δ ha hx).symm⟩
  obtain ⟨z, hz, hzc⟩ := t.exists_mem_layer_expGauge_eq_expGauge_expGauge δ two_pos
    (neg_mem (t.normalFormGauge_mem_layer_two δ a')) (t.normalFormGauge_mem_layer_two δ a)
  have hza : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge z a = a' := by
    rw [hzc, ← normalForm_def, h, normalForm_def, LieDerivation.expGauge_neg_expGauge]
  refine ⟨z, ⟨hz, hza⟩, fun y ⟨hy, hya⟩ ↦
    t.eq_of_expGauge_sub_expGauge_mem_ker_ad_e δ ha hy hz ?_⟩
  rw [hza, hya, sub_self]
  exact zero_mem _

/-- Taking the normal form is idempotent. -/
@[simp]
theorem normalForm_normalForm (t : IsSl2Triple h e f) (δ : Derivation K B B) (a : B ⊗[K] 𝔤) :
    t.normalForm δ (t.normalForm δ a) = t.normalForm δ a := by
  by_cases ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B
  · exact t.normalForm_eq_self_of_sub_mem_ker_ad_e δ (t.normalForm_sub_mem_ker_ad_e δ ha)
  · rw [t.normalForm_of_notMem δ ha, t.normalForm_of_notMem δ ha]

variable {B' : Type*} [CommRing B'] [Algebra K B'] {δ : Derivation K B B}
  {δ' : Derivation K B' B'}

section Naturality

variable {𝔤' : Type*} [LieRing 𝔤'] [LieAlgebra K 𝔤'] [FiniteDimensional K 𝔤'] {h' e' f' : 𝔤'}

/-- If the image of the gauge element of `a` has weight at least `2`, then the image of the normal
form is the gauge transform of the image of `a` by the exponential of the image of the gauge
element. -/
private theorem extendScalars_map_normalForm_eq_expGauge (t : IsSl2Triple h e f)
    (t' : IsSl2Triple h' e' f') (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) (φ : 𝔤 →ₗ⁅K⁆ 𝔤')
    {a : B ⊗[K] 𝔤} (hx : ExtendScalars.map g φ (t.normalFormGauge δ a) ∈
      ((LieFiltration.ofEigenspaceAd K h').layer 2).baseChange B') :
    ExtendScalars.map g φ (t.normalForm δ a) =
      (Lie.Derivation.ofDerivation 𝔤' δ').expGauge (ExtendScalars.map g φ (t.normalFormGauge δ a))
        (ExtendScalars.map g φ a) :=
  LieHom.map_expGauge _ (Lie.Derivation.ofDerivation_map g hg φ _)
    (t.isNilpotent_ad_of_mem_baseChange_layer zero_lt_two (t.normalFormGauge_mem_layer_two δ a))
    (t'.isNilpotent_ad_of_mem_baseChange_layer zero_lt_two hx) a

/-- **Naturality of the gauge element** in the differential algebra and in the Lie algebra. Let
`g : B → B'` be a map of differential algebras, and let `φ : 𝔤 → 𝔤'` be a homomorphism of Lie
algebras which carries the `sl₂` triple `(h, e, f)` to the `sl₂` triple `(h', e', f')`. If `a - f`
has nonnegative weight, then `g ⊗ φ` carries the gauge element of `a` to the gauge element of the
image of `a`. -/
theorem extendScalars_map_normalFormGauge (t : IsSl2Triple h e f) (t' : IsSl2Triple h' e' f')
    (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) (φ : 𝔤 →ₗ⁅K⁆ 𝔤') (hφe : φ e = e')
    (hφf : φ f = f') {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ExtendScalars.map g φ (t.normalFormGauge δ a) =
      t'.normalFormGauge δ' (ExtendScalars.map g φ a) := by
  have hφh : φ h = h' := by rw [← t.lie_e_f, LieHom.map_lie, hφe, hφf, t'.lie_e_f]
  subst hφh hφe hφf
  have hlayer : (LieFiltration.ofEigenspaceAd K h).layer 2 ≤
      ((LieFiltration.ofEigenspaceAd K (φ h)).layer 2).comap (φ : 𝔤 →ₗ[K] 𝔤') :=
    LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun l hl y hy ↦
      LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer _ hl <| Module.End.mem_eigenspace_iff.2 <|
        by simpa using congrArg φ (Module.End.mem_eigenspace_iff.1 hy)
  have hker : (ad K 𝔤 e).ker ≤ (ad K 𝔤' (φ e)).ker.comap (φ : 𝔤 →ₗ[K] 𝔤') := fun y hy ↦ by
    simpa using congrArg φ (LinearMap.mem_ker.1 hy)
  have hx := ExtendScalars.map_mem_baseChange g hlayer (t.normalFormGauge_mem_layer_two δ a)
  refine t'.eq_normalFormGauge δ' hx ?_
  rw [← t.extendScalars_map_normalForm_eq_expGauge t' g hg φ hx]
  simpa only [map_sub, ExtendScalars.map_apply_tmul, map_one] using
    ExtendScalars.map_mem_baseChange g hker (t.normalForm_sub_mem_ker_ad_e δ ha)

/-- **Naturality of the normal form** in the differential algebra and in the Lie algebra. Let
`g : B → B'` be a map of differential algebras, and let `φ : 𝔤 → 𝔤'` be a homomorphism of Lie
algebras which carries the `sl₂` triple `(h, e, f)` to the `sl₂` triple `(h', e', f')`. If `a - f`
has nonnegative weight, then `g ⊗ φ` carries the normal form of `a` to the normal form of the image
of `a`. -/
theorem extendScalars_map_normalForm (t : IsSl2Triple h e f) (t' : IsSl2Triple h' e' f')
    (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) (φ : 𝔤 →ₗ⁅K⁆ 𝔤') (hφe : φ e = e')
    (hφf : φ f = f') {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ExtendScalars.map g φ (t.normalForm δ a) = t'.normalForm δ' (ExtendScalars.map g φ a) := by
  have hx := t.extendScalars_map_normalFormGauge t' g hg φ hφe hφf ha
  rw [t.extendScalars_map_normalForm_eq_expGauge t' g hg φ
    (hx ▸ t'.normalFormGauge_mem_layer_two δ' _), hx, normalForm_def]

end Naturality

/-- **Naturality of the gauge element.** A map `g : B → B'` of differential algebras carries the
gauge element of `a` to the gauge element of the image of `a`. -/
theorem map_normalFormGauge (t : IsSl2Triple h e f) (g : B →ₐ[K] B')
    (hg : ∀ b, δ' (g b) = g (δ b)) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ExtendScalars.map g LieHom.id (t.normalFormGauge δ a) =
      t.normalFormGauge δ' (ExtendScalars.map g LieHom.id a) :=
  t.extendScalars_map_normalFormGauge t g hg _ (LieHom.id_apply e) (LieHom.id_apply f) ha

/-- **Naturality of the normal form.** A map `g : B → B'` of differential algebras carries the
normal form of `a` to the normal form of the image of `a`. -/
theorem map_normalForm (t : IsSl2Triple h e f) (g : B →ₐ[K] B')
    (hg : ∀ b, δ' (g b) = g (δ b)) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ExtendScalars.map g LieHom.id (t.normalForm δ a) =
      t.normalForm δ' (ExtendScalars.map g LieHom.id a) :=
  t.extendScalars_map_normalForm t g hg _ (LieHom.id_apply e) (LieHom.id_apply f) ha

/-! ### Coordinates of the normal form -/

section Coordinates

variable {ν : Type*} [Fintype ν]

/-- **The Drinfeld–Sokolov coordinates** of a connection `δ + a`, where `a - f` has nonnegative
weight: the coefficients `q` of its normal form `δ + f + ∑ j, q j ⊗ p j` with respect to a basis
`p` of `ker (ad e)`. They have the junk value `0` if `a - f` does not have nonnegative weight
(`IsSl2Triple.normalFormCoordinates_of_notMem`). -/
noncomputable def normalFormCoordinates (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) (a : B ⊗[K] 𝔤) : ν → B :=
  open scoped Classical in
  if ha : ∃ q : ν → B, t.normalForm δ a = sliceConnection f (fun j ↦ (p j : 𝔤)) q then ha.choose
  else 0

/-- The coordinates are characterized by the normal form. -/
theorem normalFormCoordinates_eq (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) {a : B ⊗[K] 𝔤} {q : ν → B}
    (hq : t.normalForm δ a = sliceConnection f (fun j ↦ (p j : 𝔤)) q) :
    t.normalFormCoordinates δ p a = q := by
  have ha : ∃ q : ν → B, t.normalForm δ a = sliceConnection f (fun j ↦ (p j : 𝔤)) q := ⟨q, hq⟩
  rw [normalFormCoordinates, dite_eq_left ha]
  exact sliceConnection_injective f p (ha.choose_spec.symm.trans hq)

/-- The coordinates of a connection `δ + a` are `0` by convention if `a - f` does not have
nonnegative weight. -/
theorem normalFormCoordinates_of_notMem (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∉ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalFormCoordinates δ p a = 0 := by
  refine dite_eq_right fun ⟨q, hq⟩ ↦ ha ?_
  rw [← expGauge_sub_mem_baseChange_layer_zero_iff zero_le_two
      t.f_mem_ofEigenspaceAd_layer_neg_two δ (t.normalFormGauge_mem_layer_two δ a),
    ← t.normalForm_def, hq]
  exact t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q

/-- The normal form of a connection `δ + a`, where `a - f` has nonnegative weight, is given by its
coordinates. -/
theorem sliceConnection_normalFormCoordinates (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    sliceConnection f (fun j ↦ (p j : 𝔤)) (t.normalFormCoordinates δ p a) = t.normalForm δ a := by
  obtain ⟨q, hq, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p
    (t.normalForm_sub_mem_ker_ad_e δ ha)
  have hq' : t.normalForm δ a = sliceConnection f (fun j ↦ (p j : 𝔤)) q := eq_add_of_sub_eq' hq
  rw [t.normalFormCoordinates_eq δ p hq', hq']

/-- The coordinates of the connection `δ + f + ∑ j, q j ⊗ p j` are the `q j`. -/
@[simp]
theorem normalFormCoordinates_sliceConnection (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) (q : ν → B) :
    t.normalFormCoordinates δ p (sliceConnection f (fun j ↦ (p j : 𝔤)) q) = q :=
  t.normalFormCoordinates_eq δ p (t.normalForm_eq_self_of_sub_mem_ker_ad_e δ
    (sliceConnection_sub_mem_baseChange f (fun j ↦ (p j).property) q))

/-- **Gauge invariance of the Drinfeld–Sokolov coordinates**: they do not change under the gauge
transformations by the exponentials of the elements of weight at least `2`. -/
theorem normalFormCoordinates_expGauge (t : IsSl2Triple h e f) (δ : Derivation K B B)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) {a x : B ⊗[K] 𝔤}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B) :
    t.normalFormCoordinates δ p ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a) =
      t.normalFormCoordinates δ p a := by
  by_cases ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B
  · refine t.normalFormCoordinates_eq δ p ?_
    rw [t.normalForm_expGauge δ ha hx, t.sliceConnection_normalFormCoordinates δ p ha]
  · rw [t.normalFormCoordinates_of_notMem δ p ha, t.normalFormCoordinates_of_notMem δ p
      (mt (expGauge_sub_mem_baseChange_layer_zero_iff zero_le_two
        t.f_mem_ofEigenspaceAd_layer_neg_two δ hx).1 ha)]

/-- For a connection `δ + a`, where `a - f` has nonnegative weight, the Drinfeld–Sokolov coordinates
are natural in the differential algebra. -/
theorem normalFormCoordinates_map (t : IsSl2Triple h e f) (p : Module.Basis ν K (ad K 𝔤 e).ker)
    (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalFormCoordinates δ' p (ExtendScalars.map g LieHom.id a) =
      fun j ↦ g (t.normalFormCoordinates δ p a j) :=
  t.normalFormCoordinates_eq δ' p <| by
    rw [← t.map_normalForm g hg ha, ← t.sliceConnection_normalFormCoordinates δ p ha,
      map_sliceConnection]

/-- The Drinfeld–Sokolov coordinates of the projection of an arbitrary connection onto the part
where `a - f` has nonnegative weight are natural in the differential algebra. The projection can be
taken along any complement `U` of the part of nonnegative weight of `𝔤`. -/
theorem normalFormCoordinates_affineProjection_rTensor (t : IsSl2Triple h e f)
    (p : Module.Basis ν K (ad K 𝔤 e).ker) (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b))
    {U : Submodule K 𝔤} (hU : IsCompl ((LieFiltration.ofEigenspaceAd K h).layer 0) U)
    (a : B ⊗[K] 𝔤) :
    t.normalFormCoordinates δ' p (Submodule.affineProjection _ U hU f
        (g.toLinearMap.rTensor 𝔤 a)) =
      fun j ↦ g (t.normalFormCoordinates δ p (Submodule.affineProjection _ U hU f a) j) := by
  rw [← t.normalFormCoordinates_map p g hg (Submodule.affineProjection_sub_mem _ U hU f a),
    ExtendScalars.map_lieHomId_eq_rTensor, Submodule.rTensor_affineProjection _ _ _ _ (map_one g)]

end Coordinates

end NormalForm

end IsSl2Triple

namespace TauCeti

open LieAlgebra.IsKilling

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] (b : (rootSystem H).Base) {e f : 𝔤}

/-- For the principal grading, the part of weight at least `0` is the Borel subalgebra. -/
theorem ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra :
    (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0 =
        (borelSubalgebra H b).toSubmodule := by
  rw [LieFiltration.ofEigenspaceAd_layer,
    iSup_eigenspace_ad_twoWeylVector_flip_nonneg_eq_borelSubalgebra]

/-- For the principal grading, the elements of `B ⊗ H` have weight at least `0`. -/
theorem baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero {B : Type*} [CommRing B]
    [Algebra K B] (u : B ⊗[K] H) :
    H.incl.toLinearMap.baseChange B u ∈ ((LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0).baseChange B := by
  rw [ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra]
  exact Submodule.baseChange_apply_mem_baseChange (P := ⊤)
    (fun y _ ↦ le_borelSubalgebra H b y.property) (by simp)

/-- For the principal grading, the part of weight at least `2` is the positive nilradical, since
there are no odd weights. -/
theorem ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical :
    (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2 =
        (positiveNilradical H b).toSubmodule := by
  rw [← iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical]
  refine le_antisymm (LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun j hj ↦
    le_iSup₂_of_le j (by omega) le_rfl) (iSup₂_le fun j hj ↦ ?_)
  obtain rfl | hj := (Int.add_one_le_of_lt hj).eq_or_lt
  · rw [zero_add, Int.cast_one, b.eigenspace_ad_twoWeylVector_flip_one_eq_bot]
    exact bot_le
  · exact LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer _ (by omega)

variable {b} in
/-- **The centralizer of `e` is orthogonal to the positive nilradical**, for a principal triple
`(2ρ^∨, e, f)` and every invariant form. -/
theorem _root_.IsSl2Triple.apply_eq_zero_of_mem_ker_ad_e_of_mem_positiveNilradical
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
    {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) {x y : 𝔤} (hx : x ∈ (ad K 𝔤 e).ker)
    (hy : y ∈ positiveNilradical H b) : κ x y = 0 :=
  hκ.apply_eq_zero_of_mem_ofEigenspaceAd_layer (i := 0) (j := 2) two_pos
    (t.ker_ad_e_le_layer_zero hx)
    (by rwa [ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical])

/-- For the principal grading, the root vectors of the positive roots have weight at least `2`. -/
theorem _root_.RootPairing.Base.mem_ofEigenspaceAd_twoWeylVector_flip_layer_two_of_mem_rootSpace
    {α : H.root} (hα : α ∈ posRoots (rootSystem H) b) {x : 𝔤}
    (hx : x ∈ LieAlgebra.rootSpace H (α : H → K)) :
    x ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2 := by
  rw [ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
  exact mem_positiveNilradical_of_mem_rootSpace H b hα hx

/-- **The Drinfeld–Sokolov normal form.** Let `(2ρ^∨, e, f)` be a principal `sl₂` triple of a split
semisimple Lie algebra `𝔤` with Borel subalgebra `𝔟` and positive nilradical `𝔫`, and let `δ` be a
derivation of a commutative `K`-algebra `B`. Every connection `δ + f + v` with `v ∈ B ⊗ 𝔟` is
carried into `δ + f + B ⊗ ker (ad e)` by the exponential gauge transformation of exactly one
`x ∈ B ⊗ 𝔫`. -/
theorem existsUnique_mem_positiveNilradical_expGauge_sub_mem_ker_ad_e
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) {B : Type*}
    [CommRing B] [Algebra K B] (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (borelSubalgebra H b).toSubmodule.baseChange B) :
    ∃! x, x ∈ (positiveNilradical H b).toSubmodule.baseChange B ∧
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f ∈ (ad K 𝔤 e).ker.baseChange B := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at ha
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
  exact t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha

variable {b} in
/-- **The slice decomposition `𝔟 = [f, 𝔫] ⊕ ker (ad e)`** for a principal triple `(2ρ^∨, e, f)`:
the sum of the two subspaces is `𝔟`. It is direct by `IsSl2Triple.disjoint_map_ad_f_ker_ad_e`. -/
theorem _root_.IsSl2Triple.map_ad_f_positiveNilradical_sup_ker_ad_e
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) :
    (positiveNilradical H b).toSubmodule.map (ad K 𝔤 f) ⊔ (ad K 𝔤 e).ker =
      (borelSubalgebra H b).toSubmodule := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra,
    ← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical,
    t.map_ad_f_layer_two_sup_ker_ad_e]

variable {b} in
/-- **Coordinates of the Drinfeld–Sokolov normal form, for a principal triple.** Let `p` be a basis
of `ker (ad e)`. Every connection `δ + f + v` with `v ∈ B ⊗ 𝔟` is carried to a connection
`δ + f + ∑ i, q i ⊗ p i` by the exponential gauge transformation of an `x ∈ B ⊗ 𝔫`, for exactly
one `x` and one family `q` of elements of `B`. -/
theorem _root_.IsSl2Triple.existsUnique_mem_positiveNilradical_expGauge_eq_sliceConnection
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) {B : Type*}
    [CommRing B] [Algebra K B] (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (borelSubalgebra H b).toSubmodule.baseChange B)
    {ι : Type*} [Fintype ι] (p : Module.Basis ι K (ad K 𝔤 e).ker) :
    ∃! xq : (B ⊗[K] 𝔤) × (ι → B), xq.1 ∈ (positiveNilradical H b).toSubmodule.baseChange B ∧
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge xq.1 a =
        sliceConnection f (fun i ↦ (p i : 𝔤)) xq.2 := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at ha
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
  exact t.existsUnique_mem_layer_two_expGauge_eq_sliceConnection δ ha p

variable {B : Type*} [CommRing B] [Algebra K B]

/-- For a principal triple, the gauge element of the normal form lies in `B ⊗ 𝔫`. -/
theorem normalFormGauge_mem_positiveNilradical
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
    (δ : Derivation K B B) (a : B ⊗[K] 𝔤) :
    t.normalFormGauge δ a ∈ (positiveNilradical H b).toSubmodule.baseChange B := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
  exact t.normalFormGauge_mem_layer_two δ a

/-- For a principal triple, the normal form of a connection `δ + f + v` with `v ∈ B ⊗ 𝔟` lies in
`δ + f + B ⊗ ker (ad e)`. -/
theorem normalForm_sub_mem_ker_ad_e_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
    (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (borelSubalgebra H b).toSubmodule.baseChange B) :
    t.normalForm δ a - 1 ⊗ₜ f ∈ (ad K 𝔤 e).ker.baseChange B := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at ha
  exact t.normalForm_sub_mem_ker_ad_e δ ha

/-- For a principal triple, an element `x ∈ B ⊗ 𝔫` whose exponential carries `δ + a` into
`δ + f + B ⊗ ker (ad e)` is the gauge element of `a`. -/
theorem eq_normalFormGauge_of_mem_positiveNilradical
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
    (δ : Derivation K B B) {a x : B ⊗[K] 𝔤}
    (hx : x ∈ (positiveNilradical H b).toSubmodule.baseChange B)
    (hxa : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f ∈
      (ad K 𝔤 e).ker.baseChange B) :
    x = t.normalFormGauge δ a := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hx
  exact t.eq_normalFormGauge δ hx hxa

variable {B' : Type*} [CommRing B'] [Algebra K B'] {δ : Derivation K B B}
  {δ' : Derivation K B' B'}

/-- For a principal triple, a map `g : B → B'` of differential algebras carries the gauge element of
a connection `δ + f + v` with `v ∈ B ⊗ 𝔟` to the gauge element of its image. -/
theorem map_normalFormGauge_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) (g : B →ₐ[K] B')
    (hg : ∀ b, δ' (g b) = g (δ b)) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (borelSubalgebra H b).toSubmodule.baseChange B) :
    ExtendScalars.map g LieHom.id (t.normalFormGauge δ a) =
      t.normalFormGauge δ' (ExtendScalars.map g LieHom.id a) := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at ha
  exact t.map_normalFormGauge g hg ha

/-- For a principal triple, a map `g : B → B'` of differential algebras carries the normal form of a
connection `δ + f + v` with `v ∈ B ⊗ 𝔟` to the normal form of its image. -/
theorem map_normalForm_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) (g : B →ₐ[K] B')
    (hg : ∀ b, δ' (g b) = g (δ b)) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (borelSubalgebra H b).toSubmodule.baseChange B) :
    ExtendScalars.map g LieHom.id (t.normalForm δ a) =
      t.normalForm δ' (ExtendScalars.map g LieHom.id a) := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at ha
  exact t.map_normalForm g hg ha

end TauCeti
