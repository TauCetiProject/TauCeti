/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Slice
public import TauCeti.Algebra.Lie.Filtration.Eigenvalue
public import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap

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

The normal form is compatible with maps of differential algebras `B → B'`, since these commute with
the gauge transformations involved (`LieDerivation.map_expGauge_of_mem_baseChange`).

Gauge transformations appear here through their logarithms, as `LieDerivation.expGauge`. The file
does not identify them with the points of a unipotent algebraic group.

Nothing in the argument is special to principal triples. For an arbitrary `sl₂` triple `(h, e, f)`
in a finite-dimensional Lie algebra, the same statement holds with `𝔟` and `𝔫` replaced by the sums
of the eigenspaces of `ad h` at the integers `≥ 0` and `≥ 2`
(`IsSl2Triple.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e`). By the graded form of the
decomposition `𝔤 = [f, 𝔤] ⊕ ker (ad e)`, bracketing with `f` takes the part of weight at least
`i + 2` onto a complement of `ker (ad e)` in the part of weight at least `i`, injectively for
`i = 0`; this is the hypothesis of the general slice theorem
`LieDerivation.existsUnique_mem_baseChange_expGauge_sub_mem`.

## Main results

* `IsSl2Triple.ker_ad_e_le_layer_zero`: the centralizer of `e` has nonnegative weights.
* `IsSl2Triple.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e`: the normal form for an
  arbitrary `sl₂` triple.
* `TauCeti.existsUnique_mem_positiveNilradical_expGauge_sub_mem_ker_ad_e`: the Drinfeld–Sokolov
  normal form.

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

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤}

/-- **The centralizer of the nilpositive element has nonnegative weights.** The kernel of `ad e`
lies in the sum of the eigenspaces of `ad h` at the nonnegative integers. -/
theorem ker_ad_e_le_layer_zero (t : IsSl2Triple h e f) :
    (ad K 𝔤 e).ker ≤ (LieFiltration.ofEigenspaceAd K h).layer 0 := by
  -- `ad` is by definition the action of `𝔤` on itself.
  refine (t.ker_toEnd_e_eq_iSup_inf_eigenspace (K := K) (M := 𝔤)).le.trans
    (iSup_le fun n ↦ inf_le_right.trans ?_)
  simpa [ad] using LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer (R := K) h
    (Int.natCast_nonneg n)

/-- **Transversality of the slice, existence.** An element `b` of weight at least `i` becomes an
element of the centralizer of `e` after adding `⁅y, f⁆` for some `y` of weight at least `i + 2`. -/
theorem exists_mem_layer_add_lie_mem_ker_ad_e (t : IsSl2Triple h e f) {i : ℤ} {b : 𝔤}
    (hb : b ∈ (LieFiltration.ofEigenspaceAd K h).layer i) :
    ∃ y ∈ (LieFiltration.ofEigenspaceAd K h).layer (i + 2), b + ⁅y, f⁆ ∈ (ad K 𝔤 e).ker := by
  have hle : (LieFiltration.ofEigenspaceAd K h).layer i ≤
      ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).map (ad K 𝔤 f) ⊔ (ad K 𝔤 e).ker := by
    refine LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun j hj z hz ↦ ?_
    have hz' := t.symm.eigenspace_add_two_le_map_toEnd_e_sup_ker_toEnd_f (K := K) (M := 𝔤)
      (-(j + 2 : ℤ)) (x := z) (by
        rw [Module.End.mem_eigenspace_iff] at hz ⊢
        simp_all)
    refine (sup_le_sup (Submodule.map_mono fun w hw ↦ ?_) inf_le_left :
      _ ≤ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).map (ad K 𝔤 f) ⊔ (ad K 𝔤 e).ker) hz'
    refine LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h (add_le_add_left hj 2) ?_
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, neg_lie, neg_smul,
      neg_inj] at hw
    rwa [Module.End.mem_eigenspace_iff]
  obtain ⟨_, ⟨y, hy, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 (hle hb)
  refine ⟨y, hy, ?_⟩
  rwa [ad_apply, ← lie_skew, add_right_comm, neg_add_cancel, zero_add]

/-- **Transversality of the slice, uniqueness.** An element `y` of weight at least `2` vanishes if
`⁅y, f⁆` lies in the centralizer of `e`. -/
theorem eq_zero_of_mem_layer_two_of_lie_mem_ker_ad_e (t : IsSl2Triple h e f) {y : 𝔤}
    (hy : y ∈ (LieFiltration.ofEigenspaceAd K h).layer 2) (hyf : ⁅y, f⁆ ∈ (ad K 𝔤 e).ker) :
    y = 0 := by
  -- `⁅f, y⁆` lies in `[f, 𝔤] ⊓ ker (ad e) = ⊥`, so `y` is killed by `f`.
  have hfy : y ∈ (LieModule.toEnd K 𝔤 𝔤 f).ker := by
    refine Submodule.disjoint_def.1 t.symm.isCompl_range_ad_e_ker_ad_f.disjoint _ ⟨y, rfl⟩ ?_
    rwa [LieModule.toEnd_apply_apply, ← lie_skew, neg_mem_iff]
  -- The kernel of `ad f` has nonpositive weights.
  rw [t.ker_toEnd_f_eq_iSup_inf_eigenspace] at hfy
  have hle : ⨆ n : ℕ, (LieModule.toEnd K 𝔤 𝔤 f).ker ⊓
      (LieModule.toEnd K 𝔤 𝔤 h).eigenspace (-(n : K)) ≤
        ⨆ j ∈ {j : ℤ | j ≤ 0}, (ad K 𝔤 h).eigenspace (j : K) :=
    iSup_le fun n ↦ inf_le_right.trans (le_iSup₂_of_le (-n : ℤ) (by simp) (by simp [ad]))
  have hind := (ad K 𝔤 h).eigenspaces_iSupIndep.comp (f := fun z : ℤ ↦ (z : K))
    Int.cast_injective
  have hdisj := hind.disjoint_biSup_biSup (s := {j | 2 ≤ j}) (t := {j | j ≤ 0})
    (Set.disjoint_left.2 fun j hj hj' ↦ by simp at hj hj'; omega)
  rw [LieFiltration.ofEigenspaceAd_layer] at hy
  exact Submodule.disjoint_def.1 hdisj y hy (hle hfy)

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
  refine LieDerivation.existsUnique_mem_baseChange_expGauge_sub_mem hM hN ?_
    (fun i _ b hb ↦ t.exists_mem_layer_add_lie_mem_ker_ad_e hb)
    (fun y ↦ t.eq_zero_of_mem_layer_two_of_lie_mem_ker_ad_e) δ ha
  refine LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h le_rfl ?_
  simp [t.lie_lie_smul_f K]

end IsSl2Triple

namespace TauCeti

open LieAlgebra.IsKilling

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] (b : (rootSystem H).Base) {e f : 𝔤}

/-- For the principal grading, the part of weight at least `0` is the Borel subalgebra. -/
theorem ofEigenspaceAd_twoWeylVector_flip_layer_zero :
    (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0 =
        (borelSubalgebra H b).toSubmodule := by
  rw [LieFiltration.ofEigenspaceAd_layer, iSup_eigenspace_ad_twoWeylVector_flip_nonneg]

/-- For the principal grading, the part of weight at least `2` is the positive nilradical, since
there are no odd weights. -/
theorem ofEigenspaceAd_twoWeylVector_flip_layer_two :
    (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2 =
        (positiveNilradical H b).toSubmodule := by
  rw [← iSup_eigenspace_ad_twoWeylVector_flip_pos]
  refine le_antisymm (LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun j hj ↦
    le_iSup₂_of_le j (by omega) le_rfl) (iSup₂_le fun j hj ↦ ?_)
  obtain rfl | hj := (Int.add_one_le_of_lt hj).eq_or_lt
  · rw [eigenspace_ad_twoWeylVector_flip_eq_bot b fun n hn ↦ ?_]
    · exact bot_le
    · have : ((1 : ℤ) : K) = ((2 * n : ℤ) : K) := by simpa using hn
      have := Int.cast_injective this
      omega
  · exact LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer _ (by omega)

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
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_zero] at ha
  rw [← ofEigenspaceAd_twoWeylVector_flip_layer_two]
  exact t.existsUnique_mem_layer_two_expGauge_sub_mem_ker_ad_e δ ha

end TauCeti
