/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
public import TauCeti.Algebra.Lie.Filtration.Operations
import TauCeti.Algebra.Lie.BCHGroup.Abelianization
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.LinearAlgebra.End.DiagonalAction

/-!
# A slice theorem for the exponential gauge action

Let `L` be a Lie algebra with a derivation `D` and a descending filtration `F` indexed by `ℤ`, with
a full and a vanishing layer, that is preserved by `D`. Let `f` lie in layer `-d`, and let `V` be
a submodule transverse to bracketing with `f` in the following sense:

* every `b` in a layer `i ≥ 0` becomes an element of `V` after adding `⁅y, f⁆` for some `y` in layer
  `i + d`;
* the only `y` in layer `d` with `⁅y, f⁆ ∈ V` is `0`.

Then every connection `D + a` with `a - f` in layer `0` is carried into `D + f + V` by the gauge
transformation of `exp x` for exactly one `x` in layer `d`
(`LieDerivation.existsUnique_mem_layer_expGauge_sub_mem`). The Drinfeld–Sokolov normal form of
connections and the Kostant slice are instances, for the filtration by principal degree.

The proof is by successive approximation along the filtration. If `x` and `y` lie in layer `d` and
differ by an element of layer `m`, then the gauge transforms of `D + a` by `exp x` and by `exp y`
differ by `⁅x - y, f⁆` modulo layer `m`
(`LieDerivation.expGauge_sub_expGauge_sub_lie_mem_layer`), since every other term involves an
additional bracket with layer `d`, or `D`, or the difference `a - f`. So the first transversality
condition improves an approximate solution by one step, and the second makes solutions unique.

The last section extends scalars. The hypotheses are imposed on a Lie algebra `𝔤` over `K`, and the
conclusion holds for `B ⊗ 𝔤`, with the derivation `δ ⊗ 1`, for every flat commutative `K`-algebra
`B` with a derivation `δ` (`TauCeti.existsUnique_mem_baseChange_expGauge_sub_mem`).

## Main results

* `LieDerivation.expGauge_sub_expGauge_sub_lie_mem_layer`: the leading term of the difference of two
  gauge transforms.
* `LieDerivation.exists_mem_layer_expGauge_eq_expGauge_expGauge`: the gauge transformations by the
  exponentials of a layer of positive index are closed under composition.
* `LieDerivation.expGauge_sub_mem_layer_zero_iff`: a gauge transformation by `exp x`, for `x` in
  layer `d`, preserves the connections `D + a` with `a - f` in layer `0`.
* `LieDerivation.eq_of_expGauge_sub_expGauge_mem`: two gauge transforms of `D + a` that agree modulo
  the slice come from the same element, so the action is free and the slice meets each orbit at most
  once.
* `LieDerivation.existsUnique_mem_layer_expGauge_sub_mem`: the slice theorem.
* `TauCeti.expGauge_sub_mem_baseChange_layer_zero_iff`,
  `TauCeti.eq_of_expGauge_sub_expGauge_mem_baseChange` and
  `TauCeti.existsUnique_mem_baseChange_expGauge_sub_mem`: the previous three statements after
  extension of scalars to a differential algebra.
* `TauCeti.exists_mem_baseChange_iSup_add_lie_sum_tmul_mem`: transversality to a sum of homogeneous
  elements `gⱼ` gives transversality to `∑ⱼ ψⱼ gⱼ` for suitable units `ψⱼ` of `B`.
* `TauCeti.exists_mem_smul_top_add_lie_sub_mem_baseChange_layer_zero`: under a transversality
  condition of this kind, infinitesimal gauge transformations with coefficients in an ideal of `B`
  stable under `δ` move all perturbations with coefficients in this ideal into layer `0`.
* `TauCeti.map_expGauge_of_mem_baseChange`: naturality in the differential algebra.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4, Lemma 4.2.2, for the degree-by-degree argument.
-/

public section

open Finset TauCeti
open scoped TensorProduct

namespace LieDerivation

variable {K A L : Type*} [CommRing K] [Algebra ℚ K] [CommRing A] [Algebra K A] [LieRing L]
  [LieAlgebra K L] [LieAlgebra A L] [IsScalarTower K A L] (D : LieDerivation K L L)
  {F : LieFiltration ℤ A L} {d : ℤ} {f : L}

/-- **The leading term of the difference of two gauge transforms.** Let `d ≥ 0`, let `D` preserve
the layers of `F`, and let `f` lie in layer `-d` and `a - f` in layer `0`. If `x` and `y` are
`ad`-nilpotent elements of layer `d` and `x - y` lies in layer `m`, then the gauge transforms of `a`
by `exp x` and `exp y` differ by `⁅x - y, f⁆` modulo layer `m`. -/
theorem expGauge_sub_expGauge_sub_lie_mem_layer (hD : ∀ i, ∀ x ∈ F.layer i, D x ∈ F.layer i)
    (hd : 0 ≤ d) (hf : f ∈ F.layer (-d)) {a : L} (ha : a - f ∈ F.layer 0) {x y : L}
    (hx : x ∈ F.layer d) (hy : y ∈ F.layer d) (hxn : IsNilpotent (LieAlgebra.ad K L x))
    (hyn : IsNilpotent (LieAlgebra.ad K L y)) {m : ℤ} (hxy : x - y ∈ F.layer m) :
    D.expGauge x a - D.expGauge y a - ⁅x - y, f⁆ ∈ F.layer m := by
  -- `v z = ⁅z, a⁆ - D z` agrees with `⁅z, f⁆` up to the layer of `z`.
  let v (z : L) : L := ⁅z, a⁆ - D z
  have hv {z : L} {i : ℤ} (hz : z ∈ F.layer i) : v z - ⁅z, f⁆ ∈ F.layer i := by
    have h := sub_mem (add_zero i ▸ F.lie_mem hz ha) (hD i z hz)
    rwa [lie_sub, sub_right_comm] at h
  have hv' {z : L} {i : ℤ} (hz : z ∈ F.layer i) : v z ∈ F.layer (i - d) := by
    rw [← sub_add_cancel (v z) ⁅z, f⁆]
    exact add_mem (F.antitone (by omega) (hv hz)) (sub_eq_add_neg i d ▸ F.lie_mem hz hf)
  let P (z : L) (n : ℕ) : L := (LieAlgebra.ad K L z ^ n) (v z)
  have hPsucc (z : L) (n : ℕ) : P z (n + 1) = ⁅z, P z n⁆ := by
    simp only [P, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
  have hP (n : ℕ) : P x n ∈ F.layer 0 := by
    have h := F.ad_pow_apply_mem_layer hx (hv' hx) n
    rw [ad_pow_apply_eq_ad_pow_apply A K] at h
    exact F.antitone (by rw [sub_self, add_zero]; exact nsmul_nonneg hd n) h
  have hvsub : v (x - y) = v x - v y := by simp only [v, sub_lie, map_sub]; abel
  -- The terms of positive degree of the two series agree modulo layer `m`.
  have hPsub (n : ℕ) : P x (n + 1) - P y (n + 1) ∈ F.layer m := by
    have hstep (n : ℕ) (h : P x n - P y n ∈ F.layer (m - d)) :
        P x (n + 1) - P y (n + 1) ∈ F.layer m := by
      have h' : P x (n + 1) - P y (n + 1) = ⁅x - y, P x n⁆ + ⁅y, P x n - P y n⁆ := by
        rw [hPsucc, hPsucc, sub_lie, lie_sub]
        abel
      rw [h']
      exact add_mem (add_zero m ▸ F.lie_mem hxy (hP n)) (add_sub_cancel d m ▸ F.lie_mem hy h)
    induction n with
    | zero => exact hstep 0 (by simpa [P, hvsub] using hv' hxy)
    | succ n ih => exact hstep _ (F.antitone (by omega) ih)
  obtain ⟨N, hN⟩ := hxn
  obtain ⟨N', hN'⟩ := hyn
  rw [D.expGauge_eq_sum (pow_eq_zero_of_le ((le_max_left N N').trans (Nat.le_succ _)) hN),
    D.expGauge_eq_sum (pow_eq_zero_of_le ((le_max_right N N').trans (Nat.le_succ _)) hN'),
    add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_range_succ', add_sub_assoc]
  refine add_mem (sum_mem fun n _ ↦ ?_) (by simpa [v, hvsub, P] using hv hxy)
  rw [← smul_sub]
  exact (F.layer m).smul_of_tower_mem _ (hPsub n)

section Composition
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Pointwise

omit [Algebra ℚ K] [Algebra K A] [IsScalarTower K A L] in
/-- A product of `n + 1` infinitesimal gauge transformations by elements of layer `d` has values
in layer `M + n • d` of `L`, if layer `M` is everything. -/
private theorem apply_mem_of_mem_pow_gaugeRepresentation {M : ℤ} (hM : F.layer M = ⊤) (n : ℕ)
    {g : Module.End K (L × K)}
    (hg : g ∈ (D.gaugeRepresentation '' (F.layer d : Set L)) ^ (n + 1)) (p : L × K) :
    (g p).1 ∈ F.layer (n • d + M) ∧ (g p).2 = 0 := by
  induction n generalizing g with
  | zero =>
    rw [zero_add, pow_one] at hg
    obtain ⟨x, -, rfl⟩ := hg
    rw [D.gaugeRepresentation_apply_apply, zero_nsmul, zero_add, hM]
    exact ⟨Submodule.mem_top, rfl⟩
  | succ n ih =>
    rw [pow_succ'] at hg
    obtain ⟨_, ⟨x, hx, rfl⟩, g', hg', rfl⟩ := Set.mem_mul.1 hg
    obtain ⟨h1, h2⟩ := ih hg'
    rw [mul_apply_eq_comp, D.gaugeRepresentation_apply_apply, h2, zero_smul, sub_zero, succ_nsmul',
      add_assoc]
    exact ⟨F.lie_mem hx h1, rfl⟩

/-- **Gauge transformations by a layer of positive index compose.** Let `F` have a full and a
vanishing layer, and let `d > 0`. The composite of the gauge transformations by `exp x` and `exp y`,
with `x` and `y` in layer `d`, is the gauge transformation by `exp z` for some `z` in layer `d` that
agrees with `x + y` modulo layer `d + d`. -/
theorem exists_mem_layer_expGauge_eq_expGauge_expGauge {M N : ℤ} (hM : F.layer M = ⊤)
    (hN : F.layer N = ⊥) (hd : 0 < d) {x y : L} (hx : x ∈ F.layer d) (hy : y ∈ F.layer d) :
    ∃ z ∈ F.layer d, z - (x + y) ∈ F.layer (d + d) ∧
      ∀ a, D.expGauge z a = D.expGauge x (D.expGauge y a) := by
  let := ratLieAlgebra K L
  -- Layer `d` is a nilpotent Lie algebra over `ℚ`, so its elements have a product.
  let S : LieSubalgebra ℚ L :=
    { ((F.layer d).restrictScalars K).restrictScalars ℚ with
      lie_mem' := fun hx hy ↦ F.antitone (by omega) (F.lie_mem hx hy) }
  have : LieRing.IsNilpotent S := F.isNilpotent_of_forall_mem_layer hd (fun _ hz ↦ hz) hN
  let ρ : S →ₗ⁅ℚ⁆ Module.End K (L × K) := D.gaugeRepresentation.toRatLieHom.comp S.incl
  have hρ (z : S) : ρ z = D.gaugeRepresentation z := by
    rw [LieHom.comp_apply, LieHom.toRatLieHom_apply, LieSubalgebra.coe_incl]
  have hrange : Set.range ρ ^ ((N - M).toNat + 1) ⊆ {0} := fun g hg ↦ by
    have hS : Set.range ρ = D.gaugeRepresentation '' (F.layer d : Set L) := by
      rw [Set.image_eq_range]
      exact congrArg Set.range (funext hρ)
    rw [hS] at hg
    refine LinearMap.ext fun p ↦ ?_
    obtain ⟨h1, h2⟩ := D.apply_mem_of_mem_pow_gaugeRepresentation hM _ hg p
    have h := F.antitone (?_ : N ≤ (N - M).toNat • d + M) h1
    · exact Prod.ext (by simpa [hN] using h) h2
    · rw [nsmul_eq_mul]
      nlinarith [Int.self_le_toNat (N - M)]
  have hnil {z : L} (hz : z ∈ F.layer d) : IsNilpotent (LieAlgebra.ad K L z) :=
    F.isNilpotent_ad_of_mem_layer K hd hz hM hN
  let z : S := bch ⟨x, hx⟩ ⟨y, hy⟩
  -- The elements of `S` in layer `d + d` include all brackets of `S`.
  let J : Submodule ℚ S :=
    (((F.layer (d + d)).restrictScalars K).restrictScalars ℚ).comap S.incl.toLinearMap
  have hJ : z - (⟨x, hx⟩ + ⟨y, hy⟩) ∈ J :=
    LieSubalgebra.bch_sub_add_mem ⊤ J (fun u _ v _ ↦ F.lie_mem u.property v.property)
      (LieSubalgebra.mem_top _) (LieSubalgebra.mem_top _)
  refine ⟨z, z.property, hJ, fun a ↦ ?_⟩
  have h := LinearMap.congr_fun (ρ.exp_map_bch hrange ⟨x, hx⟩ ⟨y, hy⟩) (a, 1)
  rw [mul_apply_eq_comp, hρ, hρ, hρ, D.exp_gaugeRepresentation_apply (hnil hy),
    D.exp_gaugeRepresentation_apply (hnil hx),
    D.exp_gaugeRepresentation_apply (hnil z.property)] at h
  exact congrArg Prod.fst h

end Composition

/-- Let `d ≥ 0`, let `D` preserve the layers of `F`, and let `f` lie in layer `-d`. For `x` in layer
`d`, the gauge transformation by `exp x` preserves the set of connections `D + a` with `a - f` in
layer `0`, in both directions. -/
theorem expGauge_sub_mem_layer_zero_iff (hD : ∀ i, ∀ x ∈ F.layer i, D x ∈ F.layer i)
    (hd : 0 ≤ d) (hf : f ∈ F.layer (-d)) {a x : L} (hx : x ∈ F.layer d) :
    D.expGauge x a - f ∈ F.layer 0 ↔ a - f ∈ F.layer 0 := by
  by_cases hxn : IsNilpotent (LieAlgebra.ad K L x)
  swap
  · rw [D.expGauge_of_not_isNilpotent hxn]
  have key {a x : L} (hx : x ∈ F.layer d) (hxn : IsNilpotent (LieAlgebra.ad K L x))
      (ha : a - f ∈ F.layer 0) : D.expGauge x a - f ∈ F.layer 0 := by
    have h := F.antitone hd (D.expGauge_sub_expGauge_sub_lie_mem_layer hD hd hf ha hx (zero_mem _)
      hxn (by simp) (m := d) (by simpa using hx))
    have h' : ⁅x, f⁆ ∈ F.layer 0 := add_neg_cancel d ▸ F.lie_mem hx hf
    convert add_mem (add_mem h h') ha using 1
    simp only [expGauge_zero_left, sub_zero]
    abel
  refine ⟨fun h ↦ ?_, key hx hxn⟩
  simpa using key (neg_mem hx) (by rw [map_neg]; exact hxn.neg) h

/-- If bracketing with `f`, an element of layer `-d` with `d ≤ 0`, is injective from layer `d` to
`L ⧸ V`, then layer `d` vanishes: it contains `f`, which commutes with itself. -/
private theorem eq_zero_of_mem_layer_of_nonpos (hd : d ≤ 0) (hf : f ∈ F.layer (-d))
    {V : Submodule A L} (hinj : ∀ y ∈ F.layer d, ⁅y, f⁆ ∈ V → y = 0) {y : L} (hy : y ∈ F.layer d) :
    y = 0 := by
  have hf0 : f = 0 := hinj f (F.antitone (by omega) hf) (by simp)
  exact hinj y hy (by simp [hf0])

/-- **Gauge transforms that agree modulo the slice.** Let `D`, `F`, `f` and `V` be as in the slice
theorem `LieDerivation.existsUnique_mem_layer_expGauge_sub_mem`, and let `a - f` lie in layer `0`.
If the gauge transforms of `D + a` by `exp x` and `exp y`, with `x` and `y` in layer `d`, differ by
an element of `V`, then `x = y`. For `y = 0` this says that `exp x` fixes `D + a` only if
`x = 0`. -/
theorem eq_of_expGauge_sub_expGauge_mem {M N : ℤ} (hM : F.layer M = ⊤)
    (hN : F.layer N = ⊥) (hD : ∀ i, ∀ x ∈ F.layer i, D x ∈ F.layer i)
    (hf : f ∈ F.layer (-d)) {V : Submodule A L}
    (hsurj : ∀ i, 0 ≤ i → ∀ b ∈ F.layer i, ∃ y ∈ F.layer (i + d), b + ⁅y, f⁆ ∈ V)
    (hinj : ∀ y ∈ F.layer d, ⁅y, f⁆ ∈ V → y = 0) {a : L} (ha : a - f ∈ F.layer 0) {x y : L}
    (hx : x ∈ F.layer d) (hy : y ∈ F.layer d) (hxy : D.expGauge x a - D.expGauge y a ∈ V) :
    x = y := by
  obtain hd | hd := le_or_gt d 0
  · rw [eq_zero_of_mem_layer_of_nonpos hd hf hinj hx, eq_zero_of_mem_layer_of_nonpos hd hf hinj hy]
  have hnil {x : L} (hx : x ∈ F.layer d) : IsNilpotent (LieAlgebra.ad K L x) :=
    F.isNilpotent_ad_of_mem_layer K hd hx hM hN
  have key (k : ℕ) : x - y ∈ F.layer (d + k) := by
    induction k with
    | zero => simpa using sub_mem hx hy
    | succ k ih =>
      have hr := D.expGauge_sub_expGauge_sub_lie_mem_layer hD hd.le hf ha hx hy (hnil hx)
        (hnil hy) (m := d + k) ih
      obtain ⟨z, hz, hrz⟩ := hsurj _ (by omega) _ hr
      have hxyz : x - y - z = 0 := by
        refine hinj _ (sub_mem (sub_mem hx hy) (F.antitone (by omega) hz)) ?_
        convert sub_mem hxy hrz using 1
        rw [sub_lie (x - y)]
        abel
      rw [sub_eq_zero.1 hxyz]
      exact F.antitone (by push_cast; omega) hz
  -- A layer of large enough index vanishes.
  exact sub_eq_zero.1 (by simpa [hN] using F.antitone (by omega : N ≤ d + N.toNat) (key N.toNat))

/-- **The slice theorem for the exponential gauge action.** Let `D` preserve the layers of `F`,
which has a full and a vanishing layer, let `f` lie in layer `-d`, and let `V` be transverse to
bracketing with `f` (hypotheses `hsurj` and `hinj`). Then every connection `D + a` with `a - f` in
layer `0` is carried into `D + f + V` by `exp x` for exactly one `x` in layer `d`. -/
theorem existsUnique_mem_layer_expGauge_sub_mem {M N : ℤ} (hM : F.layer M = ⊤)
    (hN : F.layer N = ⊥) (hD : ∀ i, ∀ x ∈ F.layer i, D x ∈ F.layer i)
    (hf : f ∈ F.layer (-d)) {V : Submodule A L}
    (hsurj : ∀ i, 0 ≤ i → ∀ b ∈ F.layer i, ∃ y ∈ F.layer (i + d), b + ⁅y, f⁆ ∈ V)
    (hinj : ∀ y ∈ F.layer d, ⁅y, f⁆ ∈ V → y = 0) {a : L} (ha : a - f ∈ F.layer 0) :
    ∃! x, x ∈ F.layer d ∧ D.expGauge x a - f ∈ V := by
  refine existsUnique_of_exists_of_unique ?_ fun x y ⟨hx, hxV⟩ ⟨hy, hyV⟩ ↦
    D.eq_of_expGauge_sub_expGauge_mem hM hN hD hf hsurj hinj ha hx hy
      (by simpa using sub_mem hxV hyV)
  obtain hd | hd := le_or_gt d 0
  · refine ⟨0, zero_mem _, ?_⟩
    simp [eq_zero_of_mem_layer_of_nonpos hd hf hinj (F.antitone hd ha)]
  have hnil {x : L} (hx : x ∈ F.layer d) : IsNilpotent (LieAlgebra.ad K L x) :=
    F.isNilpotent_ad_of_mem_layer K hd hx hM hN
  -- Improve `x` one layer at a time.
  have key (k : ℕ) : ∃ x ∈ F.layer d, ∃ b ∈ F.layer k, D.expGauge x a - f - b ∈ V := by
    induction k with
    | zero => exact ⟨0, zero_mem _, a - f, by simpa using ha, by simp⟩
    | succ k ih =>
      obtain ⟨x, hx, b, hb, hxb⟩ := ih
      obtain ⟨y, hy, hby⟩ := hsurj k (by positivity) b hb
      have hy' : y ∈ F.layer d := F.antitone (by omega) hy
      have hr := D.expGauge_sub_expGauge_sub_lie_mem_layer hD hd.le hf ha (add_mem hx hy') hx
        (hnil (add_mem hx hy')) (hnil hx) (m := k + d) (by simpa using hy)
      refine ⟨x + y, add_mem hx hy', _, F.antitone (by push_cast; omega) hr, ?_⟩
      convert add_mem hxb hby using 1
      rw [add_sub_cancel_left]
      abel
  obtain ⟨x, hx, b, hb, hxb⟩ := key N.toNat
  -- A layer of large enough index vanishes.
  have hb0 : b = 0 := by simpa [hN] using F.antitone (Int.self_le_toNat N) hb
  exact ⟨x, hx, by simpa [hb0] using hxb⟩

end LieDerivation

namespace TauCeti

/-! ### Extension of scalars to a differential algebra -/

section BaseChange

variable {K 𝔤 : Type*} [CommRing K] [Algebra ℚ K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  {F : LieFiltration ℤ K 𝔤} {d : ℤ} {f : 𝔤}

omit [Algebra ℚ K] in
/-- If every `b ∈ p` can be moved into `V` by adding `⁅y, f⁆` for some `y ∈ q`, then the same holds
after extension of scalars. -/
private theorem exists_mem_baseChange_add_lie_mem {p q V : Submodule K 𝔤}
    (h : ∀ b ∈ p, ∃ y ∈ q, b + ⁅y, f⁆ ∈ V) {B : Type*} [CommRing B] [Algebra K B]
    {b : B ⊗[K] 𝔤} (hb : b ∈ p.baseChange B) :
    ∃ y ∈ q.baseChange B, b + ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ V.baseChange B := by
  have hle : p ≤ q.map (LieModule.toEnd K 𝔤 𝔤 f) ⊔ V := fun b hb ↦ by
    obtain ⟨y, hy, hyV⟩ := h b hb
    refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, _, hyV, ?_⟩
    rw [LieModule.toEnd_apply_apply, ← lie_skew, add_left_comm, neg_add_cancel, add_zero]
  have hb' := Submodule.baseChange_mono B hle hb
  rw [Submodule.baseChange_sup, Submodule.baseChange_map, ← LieModule.toEnd_baseChange] at hb'
  obtain ⟨_, ⟨y, hy, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hb'
  refine ⟨y, hy, ?_⟩
  rwa [LieModule.toEnd_apply_apply, ← lie_skew, add_right_comm, neg_add_cancel, zero_add]

omit [Algebra ℚ K] in
/-- **Transversality to a rescaled element.** Let `𝔤 = ⨁ W μ`, and let `g j` be homogeneous: the
bracket with `g j` maps `W μ` to `W (τ j μ)`. Suppose that every `x` in the sum of the `W μ` for
`μ ∈ S` is moved into the sum over `U` by adding `⁅y, ∑ⱼ gⱼ⁆` for some `y` in the sum over `T`.
After extension of scalars to `B` the same holds for `∑ⱼ ψⱼ gⱼ` in place of `∑ⱼ gⱼ`, if there are
units `s μ` with `s (τ j μ) = s μ * ψ j`. -/
theorem exists_mem_baseChange_iSup_add_lie_sum_tmul_mem {Λ J : Type*} [DecidableEq Λ] [Fintype J]
    {W : Λ → Submodule K 𝔤} (hW : DirectSum.IsInternal W) {g : J → 𝔤} {τ : J → Λ → Λ}
    (hg : ∀ j μ, ∀ y ∈ W μ, ⁅y, g j⁆ ∈ W (τ j μ)) {S T U : Set Λ}
    (h : ∀ x ∈ ⨆ μ ∈ S, W μ, ∃ y ∈ ⨆ μ ∈ T, W μ, x + ⁅y, ∑ j, g j⁆ ∈ ⨆ μ ∈ U, W μ)
    {B : Type*} [CommRing B] [Algebra K B] {ψ : J → B} {s : Λ → Bˣ}
    (hs : ∀ j μ, (s (τ j μ) : B) = s μ * ψ j) {x : B ⊗[K] 𝔤}
    (hx : x ∈ (⨆ μ ∈ S, W μ).baseChange B) :
    ∃ y ∈ (⨆ μ ∈ T, W μ).baseChange B,
      x + ⁅y, ∑ j, ψ j ⊗ₜ[K] g j⁆ ∈ (⨆ μ ∈ U, W μ).baseChange B := by
  -- `σ u` multiplies the extension of `W μ` by `u μ`.
  let σ := (hW.baseChange (S := B)).diagonalAlgHom
  have hσ (u : Λ → B) {μ} {z} (hz : z ∈ (W μ).baseChange B) : σ u z = u μ • z :=
    (hW.baseChange (S := B)).diagonalAlgHom_apply_of_mem u hz
  have hmem (u : Λ → B) (V : Set Λ) {z} (hz : z ∈ (⨆ μ ∈ V, W μ).baseChange B) :
      σ u z ∈ (⨆ μ ∈ V, W μ).baseChange B := by
    suffices (⨆ μ ∈ V, W μ).baseChange B ≤ ((⨆ μ ∈ V, W μ).baseChange B).comap (σ u) from this hz
    simp only [Submodule.baseChange_iSup]
    refine iSup₂_le fun μ hμ z hz ↦ ?_
    rw [Submodule.mem_comap, hσ u hz]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz))
  have hinv (z) : σ (fun μ ↦ s μ) (σ (fun μ ↦ ↑(s μ)⁻¹) z) = z := by
    rw [← mul_apply_eq_comp, ← map_mul]
    simp [Pi.mul_def, ← Pi.one_def]
  -- `σ s` carries the bracket with `∑ⱼ gⱼ` to the bracket with `∑ⱼ ψⱼ gⱼ`.
  have hlie (y : B ⊗[K] 𝔤) :
      σ (fun μ ↦ s μ) ⁅y, 1 ⊗ₜ[K] ∑ j, g j⁆ = ⁅σ (fun μ ↦ s μ) y, ∑ j, ψ j ⊗ₜ[K] g j⁆ := by
    induction y with
    | add y z hy hz => rw [add_lie, map_add, map_add, add_lie, hy, hz]
    | tmul c y =>
      induction y using hW.induction with
      | zero => simp
      | add y z hy hz => rw [TensorProduct.tmul_add, add_lie, map_add, map_add, add_lie, hy, hz]
      | mem μ y hy =>
        simp only [hσ _ (Submodule.tmul_mem_baseChange_of_mem c hy), TensorProduct.tmul_sum,
          lie_sum, map_sum, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
          hσ _ (Submodule.tmul_mem_baseChange_of_mem c (hg _ μ y hy)), hs,
          TensorProduct.smul_tmul', smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_right_comm, mul_assoc _ c]
  obtain ⟨y, hy, hxy⟩ := exists_mem_baseChange_add_lie_mem h (hmem (fun μ ↦ ↑(s μ)⁻¹) S hx)
  refine ⟨σ (fun μ ↦ s μ) y, hmem _ T hy, ?_⟩
  simpa only [map_add, hinv, hlie] using hmem (fun μ ↦ s μ) U hxy

omit [Algebra ℚ K] in
/-- If `z ↦ ⁅z, f⁆` is injective from `p` to `𝔤 ⧸ V`, then it stays so after extension of scalars to
a flat algebra. -/
private theorem eq_zero_of_mem_baseChange_of_lie_mem {p V : Submodule K 𝔤}
    (h : ∀ y ∈ p, ⁅y, f⁆ ∈ V → y = 0) {B : Type*} [CommRing B] [Algebra K B] [Module.Flat K B]
    {y : B ⊗[K] 𝔤} (hy : y ∈ p.baseChange B) (hyV : ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ V.baseChange B) :
    y = 0 := by
  have hbot : p ⊓ V.comap (LieModule.toEnd K 𝔤 𝔤 f) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz ↦ h z hz.1 ?_
    rw [← lie_skew, neg_mem_iff]
    simpa using hz.2
  have hy' : y ∈ (p ⊓ V.comap (LieModule.toEnd K 𝔤 𝔤 f)).baseChange B := by
    rw [Submodule.baseChange_inf_of_flat, Submodule.baseChange_comap, Submodule.mem_inf,
      Submodule.mem_comap, ← LieModule.toEnd_baseChange, LieModule.toEnd_apply_apply]
    rw [← lie_skew, neg_mem_iff] at hyV
    exact ⟨hy, hyV⟩
  rwa [hbot, Submodule.baseChange_bot, Submodule.mem_bot] at hy'

/-- For `x` in the extension of layer `d ≥ 0`, the gauge transformation by `exp x` preserves the set
of connections `δ + a` with `a - f` in the extension of layer `0`, in both directions. -/
theorem expGauge_sub_mem_baseChange_layer_zero_iff (hd : 0 ≤ d) (hf : f ∈ F.layer (-d))
    {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B) {a x : B ⊗[K] 𝔤}
    (hx : x ∈ (F.layer d).baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B ↔
      a - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B := by
  simp only [← F.baseChange_layer B] at hx ⊢
  refine LieDerivation.expGauge_sub_mem_layer_zero_iff _ (fun i x hx ↦ ?_) hd ?_ hx
  · rw [LieFiltration.baseChange_layer] at hx ⊢
    exact Lie.Derivation.ofDerivation_mem_baseChange δ hx
  · rw [LieFiltration.baseChange_layer]
    exact Submodule.tmul_mem_baseChange_of_mem _ hf

omit [Algebra ℚ K] in
/-- **Infinitesimal gauge transformations move small perturbations into layer `0`.** Let `δ` be a
derivation of a commutative `K`-algebra `B` which preserves the ideal `J`. Suppose that `a` in
`B ⊗ 𝔤` is such that, for `i < 0`, every `x` in the extension of layer `i` is moved into the
extension of layer `i + 1` by adding `⁅y, a⁆` for some `y` in the extension of layer `i + 1`. Then
every `u` in `J • (B ⊗ 𝔤)` is moved into the extension of layer `0` by adding `⁅y, a⁆ - y′` for some
`y` in `J • (B ⊗ 𝔤)`, where `y′` is the derivative of `y` along `δ`. -/
theorem exists_mem_smul_top_add_lie_sub_mem_baseChange_layer_zero {M : ℤ} (hM : F.layer M = ⊤)
    {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B) {J : Ideal B}
    (hJ : ∀ b ∈ J, δ b ∈ J) {a : B ⊗[K] 𝔤}
    (hsurj : ∀ i < 0, ∀ x ∈ (F.layer i).baseChange B, ∃ y ∈ (F.layer (i + 1)).baseChange B,
      x + ⁅y, a⁆ ∈ (F.layer (i + 1)).baseChange B)
    {u : B ⊗[K] 𝔤} (hu : u ∈ J • (⊤ : Submodule B (B ⊗[K] 𝔤))) :
    ∃ y ∈ J • (⊤ : Submodule B (B ⊗[K] 𝔤)),
      u + (⁅y, a⁆ - Lie.Derivation.ofDerivation 𝔤 δ y) ∈ (F.layer 0).baseChange B := by
  -- One step: an element of layer `i < 0` is moved into layer `i + 1`.
  have hstep {i : ℤ} (hi : i < 0) {u : B ⊗[K] 𝔤} (hu : u ∈ J • (F.layer i).baseChange B) :
      ∃ y ∈ J • (⊤ : Submodule B (B ⊗[K] 𝔤)),
        u + (⁅y, a⁆ - Lie.Derivation.ofDerivation 𝔤 δ y) ∈ J • (F.layer (i + 1)).baseChange B := by
    induction hu using Submodule.smul_induction_on' with
    | smul j hj x hx =>
      obtain ⟨y, hy, hxy⟩ := hsurj i hi x hx
      refine ⟨j • y, Submodule.smul_mem_smul hj Submodule.mem_top, ?_⟩
      have h : j • x + (⁅j • y, a⁆ - Lie.Derivation.ofDerivation 𝔤 δ (j • y)) =
          j • (x + ⁅y, a⁆ - Lie.Derivation.ofDerivation 𝔤 δ y) - δ j • y := by
        rw [Lie.Derivation.ofDerivation_leibniz, smul_lie]
        module
      rw [h]
      exact sub_mem (Submodule.smul_mem_smul hj (sub_mem hxy
        (Lie.Derivation.ofDerivation_mem_baseChange δ hy))) (Submodule.smul_mem_smul (hJ j hj) hy)
    | add u _ v _ hu hv =>
      obtain ⟨y, hy, hyu⟩ := hu
      obtain ⟨z, hz, hzv⟩ := hv
      refine ⟨y + z, add_mem hy hz, ?_⟩
      convert add_mem hyu hzv using 1
      rw [add_lie, map_add, add_sub_add_comm, add_add_add_comm]
  -- Iterate the step, from a layer that is everything up to layer `0`.
  have key (n : ℕ) : ∀ u ∈ J • (F.layer (-n)).baseChange B, ∃ y ∈ J • (⊤ : Submodule B (B ⊗[K] 𝔤)),
      u + (⁅y, a⁆ - Lie.Derivation.ofDerivation 𝔤 δ y) ∈ (F.layer 0).baseChange B := by
    induction n with
    | zero => exact fun u hu ↦ ⟨0, zero_mem _, by simpa using Submodule.smul_le_right hu⟩
    | succ n ih =>
      intro u hu
      obtain ⟨y, hy, hyu⟩ := hstep (by omega) hu
      obtain ⟨z, hz, hzu⟩ := ih _ (by simpa using hyu)
      refine ⟨y + z, add_mem hy hz, ?_⟩
      rwa [add_lie, map_add, add_sub_add_comm, ← add_assoc]
  refine key M.natAbs u ?_
  rwa [← F.baseChange_layer B, F.baseChange_layer_eq_top B
    (top_le_iff.1 (hM.ge.trans (F.antitone (by omega))))]

omit [Algebra ℚ K] in
/-- The hypotheses of the slice theorem on the derivation, on `f` and on `V` pass to a flat
extension of scalars `B` and the derivation `δ ⊗ 1`. -/
private theorem slice_hypotheses_baseChange (hf : f ∈ F.layer (-d)) {V : Submodule K 𝔤}
    (hsurj : ∀ i, 0 ≤ i → ∀ b ∈ F.layer i, ∃ y ∈ F.layer (i + d), b + ⁅y, f⁆ ∈ V)
    (hinj : ∀ y ∈ F.layer d, ⁅y, f⁆ ∈ V → y = 0) {B : Type*} [CommRing B] [Algebra K B]
    [Module.Flat K B] (δ : Derivation K B B) :
    (∀ i, ∀ x ∈ (F.baseChange B).layer i,
      Lie.Derivation.ofDerivation 𝔤 δ x ∈ (F.baseChange B).layer i) ∧
    (1 : B) ⊗ₜ[K] f ∈ (F.baseChange B).layer (-d) ∧
    (∀ i, 0 ≤ i → ∀ b ∈ (F.baseChange B).layer i, ∃ y ∈ (F.baseChange B).layer (i + d),
      b + ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ V.baseChange B) ∧
    ∀ y ∈ (F.baseChange B).layer d, ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ V.baseChange B → y = 0 := by
  simp only [LieFiltration.baseChange_layer]
  exact ⟨fun _ _ hx ↦ Lie.Derivation.ofDerivation_mem_baseChange δ hx,
    Submodule.tmul_mem_baseChange_of_mem _ hf,
    fun i hi _ hb ↦ exists_mem_baseChange_add_lie_mem (hsurj i hi) hb,
    fun _ hy hyV ↦ eq_zero_of_mem_baseChange_of_lie_mem hinj hy hyV⟩

/-- **Gauge transforms that agree modulo the slice, after extension of scalars.** Let `F`, `f` and
`V` in a Lie algebra `𝔤` over `K` satisfy the hypotheses of
`LieDerivation.eq_of_expGauge_sub_expGauge_mem`, let `δ` be a derivation of a flat commutative
`K`-algebra `B`, and let `a - f` lie in the extension of layer `0`. If the gauge transforms of
`δ + a` by `exp x` and `exp y`, with `x` and `y` in the extension of layer `d`, differ by an element
of `B ⊗ V`, then `x = y`. -/
theorem eq_of_expGauge_sub_expGauge_mem_baseChange {M N : ℤ} (hM : F.layer M = ⊤)
    (hN : F.layer N = ⊥) (hf : f ∈ F.layer (-d)) {V : Submodule K 𝔤}
    (hsurj : ∀ i, 0 ≤ i → ∀ b ∈ F.layer i, ∃ y ∈ F.layer (i + d), b + ⁅y, f⁆ ∈ V)
    (hinj : ∀ y ∈ F.layer d, ⁅y, f⁆ ∈ V → y = 0) {B : Type*} [CommRing B] [Algebra K B]
    [Module.Flat K B] (δ : Derivation K B B) {a x y : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B) (hx : x ∈ (F.layer d).baseChange B)
    (hy : y ∈ (F.layer d).baseChange B)
    (hxy : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a -
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge y a ∈ V.baseChange B) :
    x = y := by
  rw [← F.baseChange_layer B] at ha hx hy
  obtain ⟨hD, hfB, hsurjB, hinjB⟩ := slice_hypotheses_baseChange hf hsurj hinj δ
  exact LieDerivation.eq_of_expGauge_sub_expGauge_mem _ (F.baseChange_layer_eq_top B hM)
    (F.baseChange_layer_eq_bot B hN) hD hfB hsurjB hinjB ha hx hy hxy

/-- **The slice theorem after extension of scalars.** Let `F`, `f` and `V` in a Lie algebra `𝔤` over
`K` satisfy the hypotheses of `LieDerivation.existsUnique_mem_layer_expGauge_sub_mem`, and let `δ`
be a derivation of a flat commutative `K`-algebra `B`. Then every connection `δ + a` with
coefficients in `B ⊗ 𝔤` and `a - f` in the extension of layer `0` is carried into `δ + f + B ⊗ V`
by `exp x` for exactly one `x` in the extension of layer `d`. -/
theorem existsUnique_mem_baseChange_expGauge_sub_mem {M N : ℤ} (hM : F.layer M = ⊤)
    (hN : F.layer N = ⊥) (hf : f ∈ F.layer (-d)) {V : Submodule K 𝔤}
    (hsurj : ∀ i, 0 ≤ i → ∀ b ∈ F.layer i, ∃ y ∈ F.layer (i + d), b + ⁅y, f⁆ ∈ V)
    (hinj : ∀ y ∈ F.layer d, ⁅y, f⁆ ∈ V → y = 0) {B : Type*} [CommRing B] [Algebra K B]
    [Module.Flat K B] (δ : Derivation K B B) {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B) :
    ∃! x, x ∈ (F.layer d).baseChange B ∧
      (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f ∈ V.baseChange B := by
  rw [← F.baseChange_layer B] at ha ⊢
  obtain ⟨hD, hfB, hsurjB, hinjB⟩ := slice_hypotheses_baseChange hf hsurj hinj δ
  exact LieDerivation.existsUnique_mem_layer_expGauge_sub_mem _ (F.baseChange_layer_eq_top B hM)
    (F.baseChange_layer_eq_bot B hN) hD hfB hsurjB hinjB ha

/-- **Naturality in the differential algebra.** A map `g : B → B'` of `K`-algebras with derivations
carries the gauge transform of `a` by `exp x`, for `x` in the extension of a layer of positive
index, to the gauge transform of the image of `a` by the exponential of the image of `x`. -/
theorem map_expGauge_of_mem_baseChange {M N : ℤ} (hM : F.layer M = ⊤) (hN : F.layer N = ⊥)
    (hd : 0 < d) {B B' : Type*} [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B']
    {δ : Derivation K B B} {δ' : Derivation K B' B'} (g : B →ₐ[K] B')
    (hg : ∀ b, δ' (g b) = g (δ b)) {x : B ⊗[K] 𝔤} (hx : x ∈ (F.layer d).baseChange B)
    (a : B ⊗[K] 𝔤) :
    LieAlgebra.ExtendScalars.map g LieHom.id ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a) =
      (Lie.Derivation.ofDerivation 𝔤 δ').expGauge (LieAlgebra.ExtendScalars.map g LieHom.id x)
        (LieAlgebra.ExtendScalars.map g LieHom.id a) := by
  have hgx : LieAlgebra.ExtendScalars.map g LieHom.id x ∈ (F.layer d).baseChange B' :=
    LieAlgebra.ExtendScalars.map_mem_baseChange g (fun _ h ↦ h) hx
  have hcomm (y : B ⊗[K] 𝔤) : Lie.Derivation.ofDerivation 𝔤 δ'
        (LieAlgebra.ExtendScalars.map g LieHom.id y) =
      LieAlgebra.ExtendScalars.map g LieHom.id (Lie.Derivation.ofDerivation 𝔤 δ y) := by
    induction y with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b z => simp [hg]
  refine LieHom.map_expGauge _ (hcomm x) ?_ ?_ a
  · exact (F.baseChange B).isNilpotent_ad_of_mem_layer K hd (by simpa using hx)
      (F.baseChange_layer_eq_top B hM) (F.baseChange_layer_eq_bot B hN)
  · exact (F.baseChange B').isNilpotent_ad_of_mem_layer K hd (by simpa using hgx)
      (F.baseChange_layer_eq_top B' hM) (F.baseChange_layer_eq_bot B' hN)

end BaseChange

end TauCeti
