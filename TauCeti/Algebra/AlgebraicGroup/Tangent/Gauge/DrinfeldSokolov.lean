/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Exponential
public import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation

/-!
# The Drinfeld–Sokolov normal form for the gauge action of a unipotent group

Let `G` be an affine group over a field `k` of characteristic zero, with commutative coordinate
Hopf algebra `H`, whose Lie algebra `𝔤` is finite-dimensional, split and semisimple. Fix a base of
its root system, with Borel subalgebra `𝔟` and positive nilradical `𝔫`, and a principal `sl₂`
triple `(2ρ^∨, e, f)`. Let `N` be a closed unipotent subgroup of `G` with Lie algebra `𝔫`, cut out
by a Hopf ideal `J`. For every commutative `k`-algebra `B` with a derivation `δ`, nonreduced
algebras included, the group `N(B)` acts by gauge transformations on the connections `δ + A` with
`A` in `Lie(G)(B) = B ⊗ 𝔤` (`Derivation.pointGauge`). The **Drinfeld–Sokolov normal form** says that
every connection `δ + f + v` with `v ∈ B ⊗ 𝔟` is carried by exactly one point of `N(B)` into
`δ + f + B ⊗ ker (ad e)`; in the namespace `TauCeti` this is
`existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e_of_sub_mem_borelSubalgebra`.

For `B = R((t))` and `δ = d/dt` this is the normal form of connections on the punctured formal disc
under the loop group `N((t))`, and for `B = R[[t]]` that of connections on the disc under `N[[t]]`,
over every `k`-algebra `R`. When `G` is adjoint these normal forms describe the `G`-opers on the
punctured disc and on the disc.

The normal form itself was constructed with Lie algebras alone, for the exponential gauge
transformations by the elements of `B ⊗ 𝔫`, in `TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov`. The group
enters through two facts: the exponential is a bijection from `Lie(N)(B) = B ⊗ 𝔫` onto `N(B)`
(`TauCeti.unipotentCommHopfAlgProperty.expLieSubalgebraEquiv`), and the point `exp x` acts on
connections by the exponential gauge transformation of `x`
(`tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv` in the same namespace).

As in the Lie algebra statement, nothing is special to principal triples: for an arbitrary `sl₂`
triple `(h, e, f)` in the Lie algebra of an arbitrary affine group with finite-dimensional Lie
algebra, `𝔟` and `𝔫` are replaced by the sums of the eigenspaces of `ad h` at the integers `≥ 0`
and `≥ 2`. In this generality the normalizing point is `IsSl2Triple.normalFormPoint`. It is the
exponential of the gauge element `IsSl2Triple.normalFormGauge`, it carries a connection to its
normal form `IsSl2Triple.normalForm`, and it is natural in the differential algebra `B`. Uniqueness
makes the action of `N(B)` on the connections considered free
(`IsSl2Triple.eq_one_of_pointGauge_eq_self`), and two of them are related by `N(B)` exactly when
their normal forms agree.

Throughout `𝔤` is `Module.Dual k (TauCeti.Bialgebra.CotangentSpace k H)`, and `B ⊗ 𝔤` is identified
with `Lie(G)(B)` by `Derivation.tangentScalarExtensionEquiv`.

## Main definitions

* `IsSl2Triple.normalFormPoint`: the point of `N(B)` that carries a connection to its normal form.

## Main results

* `IsSl2Triple.tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint`: the gauge transform by
  this point is the normal form.
* `IsSl2Triple.eq_normalFormPoint`: the characterization of this point.
* `IsSl2Triple.coe_expLieSubalgebraEquiv_symm_normalFormPoint`: the logarithm of this point is the
  gauge element `IsSl2Triple.normalFormGauge`.
* `IsSl2Triple.existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e`: the normal form
  for an arbitrary `sl₂` triple.
* `IsSl2Triple.eq_of_pointGauge_sub_pointGauge_mem_ker_ad_e`: two gauge transforms of a connection
  by points of `N(B)` that agree modulo `B ⊗ ker (ad e)` come from the same point.
* `IsSl2Triple.eq_one_of_pointGauge_eq_self`: the action of `N(B)` is free.
* `IsSl2Triple.normalForm_tangentScalarExtensionEquiv_symm_pointGauge`: the action of `N(B)` does
  not change the normal form.
* `IsSl2Triple.normalFormPoint_pointGauge` and
  `IsSl2Triple.exists_mem_quotientPointsSubgroup_pointGauge_eq_iff_normalForm_eq`: equivariance of
  the normalizing point, and the classification of connections up to `N(B)` by their normal forms.
* `IsSl2Triple.mapValue_normalFormPoint` and
  `IsSl2Triple.mapValue_eq_of_pointGauge_sub_mem_ker_ad_e`: naturality in the differential algebra.
* `existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e_of_sub_mem_borelSubalgebra`
  and `eq_one_of_pointGauge_eq_self_of_sub_mem_borelSubalgebra`, both in the namespace `TauCeti`:
  the normal form and the freeness for a principal triple, in terms of `𝔟` and `𝔫`.
* `tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_borelSubalgebra_iff` in the same namespace:
  `N(B)` preserves the connections `δ + f + v` with `v ∈ B ⊗ 𝔟`.
* `mapValue_eq_of_pointGauge_sub_mem_ker_ad_e_of_le_positiveNilradical` in the same namespace: for a
  principal triple, the points of the normal form are natural in the differential algebra.
* `eq_normalFormPoint_of_eq_positiveNilradical`,
  `normalFormPoint_pointGauge_of_sub_mem_borelSubalgebra` and
  `mapValue_normalFormPoint_of_sub_mem_borelSubalgebra` in the same namespace: the characterization,
  equivariance and naturality of the normalizing point for a principal triple. The lemmas on
  its logarithm and on the gauge transform by it have no hypothesis on weights and apply as they
  stand.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4, Lemma 4.2.2.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

open LieAlgebra TensorProduct WithConv TauCeti

namespace IsSl2Triple

variable {k H : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {h e f : Module.Dual k (Bialgebra.CotangentSpace k H)} {J : HopfIdeal k H}
  {B : Type*} [CommRing B] [Algebra k B]

variable (hLie : (LieFiltration.ofEigenspaceAd k h).layer 2 ≤
    (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap)

include hLie in
/-- If the Lie algebra of the subgroup cut out by `J` contains the part of weight at least `2`, then
the gauge elements of the normal form are `B`-valued tangent vectors of this subgroup. -/
theorem tangentScalarExtensionEquiv_normalFormGauge_mem_lieSubalgebra (t : IsSl2Triple h e f)
    (δ : Derivation k B B) (a : B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :
    Derivation.tangentScalarExtensionEquiv (t.normalFormGauge δ a) ∈ J.lieSubalgebra (B := B) :=
  (J.tangentScalarExtensionEquiv_mem_lieSubalgebra_iff _).2
    (Submodule.baseChange_mono B hLie (t.normalFormGauge_mem_layer_two δ a))

/-- **The normalizing point of the Drinfeld–Sokolov normal form.** Let `N` be the closed unipotent
subgroup cut out by `J`, and let its Lie algebra contain the part of weight at least `2`. For a
connection `δ + A` with `A - f` of nonnegative weight, this is the point of `N(B)` with logarithm
the gauge element `IsSl2Triple.normalFormGauge`, and its gauge transformation carries `δ + A` into
`δ + f + B ⊗ ker (ad e)`. If the Lie algebra of `N` is the part of weight at least `2`, it is the
only such point (`IsSl2Triple.eq_normalFormPoint`). For all other `A` it takes the junk value
`1`. -/
noncomputable def normalFormPoint (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B) :=
  letI : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  unipotentCommHopfAlgProperty.expLieSubalgebraEquiv hJ B
    ⟨Derivation.tangentScalarExtensionEquiv
        (t.normalFormGauge δ (Derivation.tangentScalarExtensionEquiv.symm A)),
      t.tangentScalarExtensionEquiv_normalFormGauge_mem_lieSubalgebra hLie δ _⟩

/-- The normalizing point is the exponential of the gauge element of the normal form. -/
theorem normalFormPoint_eq_expLieSubalgebraEquiv (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    [inst : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))] (δ : Derivation k B B)
    (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    t.normalFormPoint hLie hJ δ A = unipotentCommHopfAlgProperty.expLieSubalgebraEquiv hJ B
      ⟨Derivation.tangentScalarExtensionEquiv
          (t.normalFormGauge δ (Derivation.tangentScalarExtensionEquiv.symm A)),
        t.tangentScalarExtensionEquiv_normalFormGauge_mem_lieSubalgebra hLie δ _⟩ := by
  rw [normalFormPoint]
  congr!
  exact Subsingleton.elim _ _

/-- **Recovery of the gauge element.** The logarithm of the normalizing point is the gauge element
of the normal form. -/
@[simp]
theorem coe_expLieSubalgebraEquiv_symm_normalFormPoint (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))] (δ : Derivation k B B)
    (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    ((unipotentCommHopfAlgProperty.expLieSubalgebraEquiv hJ B).symm
        (t.normalFormPoint hLie hJ δ A) : Derivation k H (Bialgebra.CounitAlgebra k H B)) =
      Derivation.tangentScalarExtensionEquiv
        (t.normalFormGauge δ (Derivation.tangentScalarExtensionEquiv.symm A)) := by
  rw [t.normalFormPoint_eq_expLieSubalgebraEquiv hLie hJ δ A, Equiv.symm_apply_apply]

/-- The normalizing point is `1` exactly when the gauge element of the normal form is `0`. -/
theorem normalFormPoint_eq_one_iff (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)} :
    t.normalFormPoint hLie hJ δ A = 1 ↔
      t.normalFormGauge δ (Derivation.tangentScalarExtensionEquiv.symm A) = 0 := by
  let : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  rw [← (hJ.expLieSubalgebraEquiv B).symm.apply_eq_iff_eq, hJ.expLieSubalgebraEquiv_symm_one,
    Subtype.ext_iff, coe_expLieSubalgebraEquiv_symm_normalFormPoint, ZeroMemClass.coe_zero,
    LinearEquiv.map_eq_zero_iff]

/-- If `A - f` does not have nonnegative weight, then the normalizing point is `1`. -/
theorem normalFormPoint_of_notMem (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∉
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B) :
    t.normalFormPoint hLie hJ δ A = 1 :=
  (t.normalFormPoint_eq_one_iff hLie hJ δ).2 (t.normalFormGauge_of_notMem δ hA)

/-- The normalizing point of a connection that already lies in `δ + f + B ⊗ ker (ad e)` is `1`. -/
@[simp]
theorem normalFormPoint_eq_one_of_sub_mem_ker_ad_e (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈ (ad k _ e).ker.baseChange B) :
    t.normalFormPoint hLie hJ δ A = 1 :=
  (t.normalFormPoint_eq_one_iff hLie hJ δ).2 (t.normalFormGauge_eq_zero_of_sub_mem_ker_ad_e δ hA)

/-- The normalizing point carries a connection to its Drinfeld–Sokolov normal form. -/
@[simp]
theorem tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    Derivation.tangentScalarExtensionEquiv.symm
        (δ.pointGauge (t.normalFormPoint hLie hJ δ A : WithConv (H →ₐ[k] B)) A) =
      t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm A) := by
  let : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  rw [t.normalFormPoint_eq_expLieSubalgebraEquiv hLie hJ δ A,
    hJ.tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv, normalForm_def]

/-- **Gauge transforms that agree modulo the centralizer of `e`.** Let `N` be a closed unipotent
subgroup of `G` with Lie algebra contained in the part of weight at least `2`, and let `A - f` have
nonnegative weight. If the gauge transforms of `δ + A` by two points of `N(B)` differ by an element
of `B ⊗ ker (ad e)`, then the points are equal. -/
theorem eq_of_pointGauge_sub_pointGauge_mem_ker_ad_e (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B)
    {m n : WithConv (H →ₐ[k] B)}
    (hm : m ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
    (hmn : Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge m A) -
      Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A) ∈
        (ad k _ e).ker.baseChange B) : m = n := by
  let : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  -- Write `m = exp x` and `n = exp y` with `x` and `y` of weight at least `2`.
  obtain ⟨⟨x, hx⟩, hxm⟩ := (hJ.expLieSubalgebraEquiv B).surjective ⟨m, hm⟩
  obtain ⟨⟨y, hy⟩, hyn⟩ := (hJ.expLieSubalgebraEquiv B).surjective ⟨n, hn⟩
  obtain rfl := congrArg Subtype.val hxm
  obtain rfl := congrArg Subtype.val hyn
  obtain ⟨x, rfl⟩ := Derivation.tangentScalarExtensionEquiv.surjective x
  obtain ⟨y, rfl⟩ := Derivation.tangentScalarExtensionEquiv.surjective y
  rw [hJ.tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv,
    hJ.tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv] at hmn
  have hx' := (J.tangentScalarExtensionEquiv_mem_lieSubalgebra_iff x).1 hx
  have hy' := (J.tangentScalarExtensionEquiv_mem_lieSubalgebra_iff y).1 hy
  obtain rfl := t.eq_of_expGauge_sub_expGauge_mem_ker_ad_e δ hA
    (Submodule.baseChange_mono B hLie hx') (Submodule.baseChange_mono B hLie hy') hmn
  rfl

/-- **Characterization of the normalizing point.** Let the Lie algebra of `N` be the part of weight
at least `2`. A point of `N(B)` that carries `δ + A` into `δ + f + B ⊗ ker (ad e)` is the
normalizing point of `A`. -/
theorem eq_normalFormPoint (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {n : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)}
    (hn : Derivation.tangentScalarExtensionEquiv.symm
        (δ.pointGauge (n : WithConv (H →ₐ[k] B)) A) - 1 ⊗ₜ f ∈ (ad k _ e).ker.baseChange B) :
    n = t.normalFormPoint hLie.ge hJ δ A := by
  have hA := (hJ.tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_baseChange_layer_zero_iff
    hLie.le zero_le_two t.f_mem_ofEigenspaceAd_layer_neg_two δ n.property).1
      (Submodule.baseChange_mono B t.ker_ad_e_le_layer_zero hn)
  refine Subtype.ext (t.eq_of_pointGauge_sub_pointGauge_mem_ker_ad_e hLie.le hJ δ hA n.property
    (t.normalFormPoint hLie.ge hJ δ A).property ?_)
  rw [tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint]
  simpa only [sub_sub_sub_cancel_right] using sub_mem hn (t.normalForm_sub_mem_ker_ad_e δ hA)

/-- **The Drinfeld–Sokolov normal form for an arbitrary `sl₂` triple and a unipotent group.** Let
`(h, e, f)` be an `sl₂` triple in the Lie algebra of an affine group `G` over a field of
characteristic zero, and let `N` be a closed unipotent subgroup of `G` with Lie algebra the part of
weight at least `2`. Every connection `δ + A` over `B` with `A - f` of nonnegative weight is carried
into `δ + f + B ⊗ ker (ad e)` by the gauge transformation of exactly one point of `N(B)`. -/
theorem existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e
    (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B) :
    ∃! n : WithConv (H →ₐ[k] B),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B) ∧
        Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A) - 1 ⊗ₜ f ∈
          (ad k _ e).ker.baseChange B := by
  refine ⟨t.normalFormPoint hLie.ge hJ δ A, ⟨(t.normalFormPoint hLie.ge hJ δ A).property, ?_⟩,
    fun n ⟨hnJ, hn⟩ ↦ congrArg Subtype.val (t.eq_normalFormPoint hLie hJ δ (n := ⟨n, hnJ⟩) hn)⟩
  rw [tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint]
  exact t.normalForm_sub_mem_ker_ad_e δ hA

/-- **The unipotent group acts freely.** Let `N` be a closed unipotent subgroup of `G` with Lie
algebra contained in the part of weight at least `2`. A point of `N(B)` that fixes a connection
`δ + A` with `A - f` of nonnegative weight is the identity. -/
theorem eq_one_of_pointGauge_eq_self (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B)
    {n : WithConv (H →ₐ[k] B)}
    (hnJ : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
    (hn : δ.pointGauge n A = A) : n = 1 :=
  t.eq_of_pointGauge_sub_pointGauge_mem_ker_ad_e hLie hJ δ hA hnJ (one_mem _)
    (by rw [hn, δ.pointGauge_one, sub_self]; exact zero_mem _)

/-- **Equivariance of the normalizing point.** Let the Lie algebra of `N` be the part of weight at
least `2`. For a connection `δ + A` with `A - f` of nonnegative
weight and a point `n` of `N(B)`, the normalizing point of the gauge transform of `A` by `n` is that
of `A` times `n⁻¹`. -/
theorem normalFormPoint_pointGauge (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B)
    (n : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    t.normalFormPoint hLie.ge hJ δ (δ.pointGauge (n : WithConv (H →ₐ[k] B)) A) =
      t.normalFormPoint hLie.ge hJ δ A * n⁻¹ := by
  refine (t.eq_normalFormPoint hLie hJ δ ?_).symm
  rw [Subgroup.coe_mul, Subgroup.coe_inv, δ.pointGauge_mul, δ.pointGauge_inv_pointGauge,
    tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint]
  exact t.normalForm_sub_mem_ker_ad_e δ hA

/-- **Invariance of the normal form.** Let the Lie algebra of `N` be contained in the part of weight
at least `2`. For a connection `δ + A` with `A - f` of nonnegative weight, gauge transformations by
points of `N(B)` do not change the Drinfeld–Sokolov normal form. -/
theorem normalForm_tangentScalarExtensionEquiv_symm_pointGauge (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B)
    {n : WithConv (H →ₐ[k] B)}
    (hnJ : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A)) =
      t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm A) := by
  let : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  -- Write `n = exp x` with `x` of weight at least `2`.
  obtain ⟨⟨x, hx⟩, hxn⟩ := (hJ.expLieSubalgebraEquiv B).surjective ⟨n, hnJ⟩
  obtain rfl := congrArg Subtype.val hxn
  obtain ⟨x, rfl⟩ := Derivation.tangentScalarExtensionEquiv.surjective x
  rw [hJ.tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv]
  exact t.normalForm_expGauge δ hA (Submodule.baseChange_mono B hLie
    ((J.tangentScalarExtensionEquiv_mem_lieSubalgebra_iff x).1 hx))

/-- **The normal form classifies connections up to `N(B)`.** Let the Lie algebra of `N` be the part
of weight at least `2`, and let `δ + A` be a connection with `A - f` of nonnegative weight. A
connection `δ + A'` is a gauge transform of `δ + A` by a point of `N(B)` exactly when the two have
the same Drinfeld–Sokolov normal form. The weight of `A' - f` need not be assumed. -/
theorem exists_mem_quotientPointsSubgroup_pointGauge_eq_iff_normalForm_eq (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (δ : Derivation k B B) {A A' : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B) :
    (∃ n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B),
        δ.pointGauge n A = A') ↔
      t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm A) =
        t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm A') := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (t.normalForm_tangentScalarExtensionEquiv_symm_pointGauge hLie.le hJ δ hA hn).symm
  · intro h
    rw [← t.tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint hLie.ge hJ,
      ← t.tangentScalarExtensionEquiv_symm_pointGauge_normalFormPoint hLie.ge hJ] at h
    refine ⟨_, ((t.normalFormPoint hLie.ge hJ δ A')⁻¹ *
      t.normalFormPoint hLie.ge hJ δ A).property, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, δ.pointGauge_mul,
      Derivation.tangentScalarExtensionEquiv.symm.injective h, δ.pointGauge_inv_pointGauge]

/-- **Naturality of the points that carry connections into the slice.** Let `N` be a closed
unipotent subgroup of `G` with Lie algebra contained in the part of weight at least `2`, and let
`g : B → B'` be a map of differential algebras. If a point `n` of `N(B)` carries `δ + A` into
`δ + f + B ⊗ ker (ad e)` and a point `n'` of `N(B')` carries the image of `δ + A` into
`δ' + f + B' ⊗ ker (ad e)`, then `n'` is the image of `n`. -/
theorem mapValue_eq_of_pointGauge_sub_mem_ker_ad_e (t : IsSl2Triple h e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (LieFiltration.ofEigenspaceAd k h).layer 2)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B' : Type*} [CommRing B'] [Algebra k B'] {δ : Derivation k B B} {δ' : Derivation k B' B'}
    (g : B →ₐ[k] B') (hg : ∀ b, δ' (g b) = g (δ b))
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {n : WithConv (H →ₐ[k] B)} {n' : WithConv (H →ₐ[k] B')}
    (hnJ : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
    (hn'J : n' ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B'))
    (hn : Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A) - 1 ⊗ₜ f ∈
      (ad k _ e).ker.baseChange B)
    (hn' : Derivation.tangentScalarExtensionEquiv.symm
      (δ'.pointGauge n' (Derivation.mapValue g A)) - 1 ⊗ₜ f ∈ (ad k _ e).ker.baseChange B') :
    AlgHom.mapValue g n = n' := by
  refine t.eq_of_pointGauge_sub_pointGauge_mem_ker_ad_e hLie hJ δ'
    ((hJ.tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_baseChange_layer_zero_iff hLie
      zero_le_two t.f_mem_ofEigenspaceAd_layer_neg_two δ' hn'J).1
        (Submodule.baseChange_mono B' t.ker_ad_e_le_layer_zero hn'))
    (CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup (.of k H) J g hnJ) hn'J ?_
  have h := Derivation.tangentScalarExtensionEquiv_symm_mapValue_sub_mem_baseChange g hn
  rw [δ.mapValue_pointGauge g δ' hg] at h
  simpa only [sub_sub_sub_cancel_right] using sub_mem h hn'

/-- **Naturality of the normalizing point.** For a connection `δ + A` with `A - f` of nonnegative
weight, a map `g : B → B'` of differential algebras carries the normalizing point of `A` to the
normalizing point of the image of `A`. -/
theorem mapValue_normalFormPoint (t : IsSl2Triple h e f)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B' : Type*} [CommRing B'] [Algebra k B'] {δ : Derivation k B B} {δ' : Derivation k B' B'}
    (g : B →ₐ[k] B') (hg : ∀ b, δ' (g b) = g (δ b))
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd k h).layer 0).baseChange B) :
    AlgHom.mapValue g (t.normalFormPoint hLie hJ δ A : WithConv (H →ₐ[k] B)) =
      t.normalFormPoint hLie hJ δ' (Derivation.mapValue g A) := by
  let : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  let : Algebra ℚ (B' ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B' ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  -- On both sides the logarithm is the image of the gauge element of `A`.
  have hx := t.map_normalFormGauge g hg hA
  have hid : (LieHom.id : Module.Dual k (Bialgebra.CotangentSpace k H) →ₗ⁅k⁆ _).toLinearMap =
      LinearMap.id := LinearMap.ext LieHom.id_apply
  rw [ExtendScalars.map_apply, ExtendScalars.map_apply, hid, ← LinearMap.rTensor_def] at hx
  rw [t.normalFormPoint_eq_expLieSubalgebraEquiv, t.normalFormPoint_eq_expLieSubalgebraEquiv,
    hJ.mapValue_expLieSubalgebraEquiv]
  simp only [Derivation.mapValue_tangentScalarExtensionEquiv,
    Derivation.tangentScalarExtensionEquiv_symm_mapValue, hx]

end IsSl2Triple

namespace TauCeti

open LieAlgebra.IsKilling

variable {k H : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
  {𝔥 : LieSubalgebra k (Module.Dual k (Bialgebra.CotangentSpace k H))} [𝔥.IsCartanSubalgebra]
  [LieModule.IsTriangularizable k 𝔥 (Module.Dual k (Bialgebra.CotangentSpace k H))]
  (b : (rootSystem 𝔥).Base) {e f : Module.Dual k (Bialgebra.CotangentSpace k H)}
  {J : HopfIdeal k H}

/-- **The Drinfeld–Sokolov normal form.** Let `G` be an affine group over a field of characteristic
zero with split semisimple Lie algebra, let `(2ρ^∨, e, f)` be a principal `sl₂` triple, `𝔟` the
Borel subalgebra and `N` a closed unipotent subgroup of `G` whose Lie algebra is the positive
nilradical. Every connection `δ + f + v` over `B` with `v ∈ B ⊗ 𝔟` is carried into
`δ + f + B ⊗ ker (ad e)` by the gauge transformation of exactly one point of `N(B)`. -/
theorem
    existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B : Type*} [CommRing B] [Algebra k B] (δ : Derivation k B B)
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      (borelSubalgebra 𝔥 b).toSubmodule.baseChange B) :
    ∃! n : WithConv (H →ₐ[k] B),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B) ∧
        Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A) - 1 ⊗ₜ f ∈
          (ad k _ e).ker.baseChange B := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at hA
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hLie
  exact t.existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e hLie hJ δ hA

/-- For a principal triple and a closed unipotent subgroup `N` with Lie algebra contained in `𝔫`, a
point of `N(B)` that fixes a connection `δ + f + v` with `v ∈ B ⊗ 𝔟` is the identity. -/
theorem eq_one_of_pointGauge_eq_self_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B : Type*} [CommRing B] [Algebra k B] (δ : Derivation k B B)
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      (borelSubalgebra 𝔥 b).toSubmodule.baseChange B)
    {n : WithConv (H →ₐ[k] B)}
    (hnJ : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
    (hn : δ.pointGauge n A = A) : n = 1 := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at hA
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hLie
  exact t.eq_one_of_pointGauge_eq_self hLie hJ δ hA hnJ hn

/-- For a principal triple and a closed unipotent subgroup `N` with Lie algebra `𝔫`, a point of
`N(B)` that carries `δ + A` into `δ + f + B ⊗ ker (ad e)` is the normalizing point of `A`. -/
theorem eq_normalFormPoint_of_eq_positiveNilradical
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B : Type*} [CommRing B] [Algebra k B] (δ : Derivation k B B)
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {n : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)}
    (hn : Derivation.tangentScalarExtensionEquiv.symm
        (δ.pointGauge (n : WithConv (H →ₐ[k] B)) A) - 1 ⊗ₜ f ∈ (ad k _ e).ker.baseChange B) :
    n = t.normalFormPoint
      ((ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).trans_le hLie.ge)
        hJ δ A :=
  t.eq_normalFormPoint
    (hLie.trans (ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).symm) hJ δ hn

/-- For a principal triple and a closed unipotent subgroup `N` with Lie algebra `𝔫`, the normalizing
point of the gauge transform of a connection `δ + f + v`, with `v ∈ B ⊗ 𝔟`, by a point `n` of `N(B)`
is that of `δ + f + v` times `n⁻¹`. -/
theorem normalFormPoint_pointGauge_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B : Type*} [CommRing B] [Algebra k B] (δ : Derivation k B B)
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      (borelSubalgebra 𝔥 b).toSubmodule.baseChange B)
    (n : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    t.normalFormPoint
        ((ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).trans_le hLie.ge)
          hJ δ (δ.pointGauge (n : WithConv (H →ₐ[k] B)) A) =
      t.normalFormPoint
        ((ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).trans_le hLie.ge)
          hJ δ A * n⁻¹ := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at hA
  exact t.normalFormPoint_pointGauge
    (hLie.trans (ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).symm)
      hJ δ hA n

/-- For a principal triple and a closed unipotent subgroup `N` whose Lie algebra contains `𝔫`, a map
`g : B → B'` of differential algebras carries the normalizing point of a connection `δ + f + v`,
with `v ∈ B ⊗ 𝔟`, to the normalizing point of its image. -/
theorem mapValue_normalFormPoint_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (positiveNilradical 𝔥 b).toSubmodule ≤ (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B B' : Type*} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {δ : Derivation k B B}
    {δ' : Derivation k B' B'} (g : B →ₐ[k] B') (hg : ∀ b, δ' (g b) = g (δ b))
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      (borelSubalgebra 𝔥 b).toSubmodule.baseChange B) :
    AlgHom.mapValue g (t.normalFormPoint
        ((ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).trans_le hLie)
          hJ δ A : WithConv (H →ₐ[k] B)) =
      t.normalFormPoint
        ((ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical b).trans_le hLie) hJ δ'
          (Derivation.mapValue g A) := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at hA
  exact t.mapValue_normalFormPoint _ hJ g hg hA

/-- **Functoriality of the normal form in the differential algebra.** For a principal triple and a
closed unipotent subgroup `N` with Lie algebra contained in `𝔫`, let `g : B → B'` be a map of
differential algebras. If a point `n` of `N(B)` carries `δ + A` into `δ + f + B ⊗ ker (ad e)` and a
point `n'` of `N(B')` carries the image of `δ + A` into `δ' + f + B' ⊗ ker (ad e)`, then `n'` is the
image of `n`. -/
theorem mapValue_eq_of_pointGauge_sub_mem_ker_ad_e_of_le_positiveNilradical
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B B' : Type*} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {δ : Derivation k B B}
    {δ' : Derivation k B' B'} (g : B →ₐ[k] B') (hg : ∀ b, δ' (g b) = g (δ b))
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {n : WithConv (H →ₐ[k] B)} {n' : WithConv (H →ₐ[k] B')}
    (hnJ : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
    (hn'J : n' ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B'))
    (hn : Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A) - 1 ⊗ₜ f ∈
      (ad k _ e).ker.baseChange B)
    (hn' : Derivation.tangentScalarExtensionEquiv.symm
      (δ'.pointGauge n' (Derivation.mapValue g A)) - 1 ⊗ₜ f ∈ (ad k _ e).ker.baseChange B') :
    AlgHom.mapValue g n = n' := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hLie
  exact t.mapValue_eq_of_pointGauge_sub_mem_ker_ad_e hLie hJ g hg hnJ hn'J hn hn'

/-- For a principal triple, the points of a closed unipotent subgroup with Lie algebra contained in
`𝔫` preserve the connections `δ + f + v` with `v ∈ B ⊗ 𝔟`. -/
theorem tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_borelSubalgebra_iff
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B : Type*} [CommRing B] [Algebra k B] (δ : Derivation k B B)
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)} {n : WithConv (H →ₐ[k] B)}
    (hnJ : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    Derivation.tangentScalarExtensionEquiv.symm (δ.pointGauge n A) - 1 ⊗ₜ f ∈
        (borelSubalgebra 𝔥 b).toSubmodule.baseChange B ↔
      Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
        (borelSubalgebra 𝔥 b).toSubmodule.baseChange B := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra]
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hLie
  exact hJ.tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_baseChange_layer_zero_iff hLie
    zero_le_two t.f_mem_ofEigenspaceAd_layer_neg_two δ hnJ

/-- For a principal triple, a connection `δ + A'` is a gauge transform of `δ + f + v`, with
`v ∈ B ⊗ 𝔟`, by a point of `N(B)` exactly when the two have the same Drinfeld–Sokolov normal
form. -/
theorem
    exists_mem_quotientPointsSubgroup_pointGauge_eq_iff_normalForm_eq_of_sub_mem_borelSubalgebra
    (t : IsSl2Triple ((twoWeylVector (rootSystem 𝔥).flip b.flip : 𝔥) :
      Module.Dual k (Bialgebra.CotangentSpace k H)) e f)
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (positiveNilradical 𝔥 b).toSubmodule)
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {B : Type*} [CommRing B] [Algebra k B] (δ : Derivation k B B)
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈
      (borelSubalgebra 𝔥 b).toSubmodule.baseChange B) :
    (∃ n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B),
        δ.pointGauge n A = A') ↔
      t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm A) =
        t.normalForm δ (Derivation.tangentScalarExtensionEquiv.symm A') := by
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra] at hA
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hLie
  exact t.exists_mem_quotientPointsSubgroup_pointGauge_eq_iff_normalForm_eq hLie hJ δ hA

end TauCeti
