/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Derivation.Gauge.AdConnection
public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
public import TauCeti.Algebra.Lie.Filtration.Operations
import TauCeti.Algebra.Lie.BCHGroup.Abelianization
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.InnerAutomorphism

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

* `LieDerivation.adConnection_sub_lie_mem_layer` and `LieDerivation.adConnection_mem_layer`: the
  adjoint connection of `D + a` agrees with the bracket with `f` up to terms which do not lower the
  layer, so it maps layer `i` into layer `i - d`.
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
* `Derivation.ofDerivation_adConnection_sub_lie_mem_baseChange_layer` and
  `Derivation.ofDerivation_adConnection_mem_baseChange_layer`: the statements on the adjoint
  connection after extension of scalars to a differential algebra.
* `TauCeti.expGauge_sub_mem_baseChange_layer_zero_iff`,
  `TauCeti.eq_of_expGauge_sub_expGauge_mem_baseChange` and
  `TauCeti.existsUnique_mem_baseChange_expGauge_sub_mem`: the last three statements on gauge
  transformations after extension of scalars to a differential algebra.
* `TauCeti.exists_mem_smul_top_add_lie_sub_mem_baseChange_layer_zero`: for a filtration with a full
  layer, if for `i < 0` every element of layer `i` is moved into layer `i + 1` by adding `⁅y, a⁆`
  for some `y` in layer `i + 1`, then infinitesimal gauge transformations with
  coefficients in an ideal of `B` stable under `δ` move all perturbations with coefficients in this
  ideal into layer `0`.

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

omit [Algebra ℚ K] [Algebra K A] [IsScalarTower K A L] in
/-- **The leading term of the adjoint connection.** Let `D` preserve the layers of `F` and let
`a - f` lie in layer `0`. On layer `i`, the adjoint connection of `D + a` agrees with the bracket
with `f` modulo layer `i`. -/
theorem adConnection_sub_lie_mem_layer (hD : ∀ i, ∀ x ∈ F.layer i, D x ∈ F.layer i) {a x : L}
    (ha : a - f ∈ F.layer 0) {i : ℤ} (hx : x ∈ F.layer i) :
    D.adConnection a x - ⁅f, x⁆ ∈ F.layer i := by
  rw [adConnection_apply, add_sub_assoc, ← sub_lie]
  exact add_mem (hD i x hx) (zero_add i ▸ F.lie_mem ha hx)

omit [Algebra ℚ K] [Algebra K A] [IsScalarTower K A L] in
/-- Let `D` preserve the layers of `F`, let `f` lie in layer `-d` for `d ≥ 0`, and let `a - f` lie
in layer `0`. The adjoint connection of `D + a` maps layer `i` into layer `i - d`. -/
theorem adConnection_mem_layer (hD : ∀ i, ∀ x ∈ F.layer i, D x ∈ F.layer i) (hd : 0 ≤ d)
    (hf : f ∈ F.layer (-d)) {a x : L} (ha : a - f ∈ F.layer 0) {i : ℤ} (hx : x ∈ F.layer i) :
    D.adConnection a x ∈ F.layer (i - d) := by
  rw [← sub_add_cancel (D.adConnection a x) ⁅f, x⁆]
  exact add_mem (F.antitone (by omega) (D.adConnection_sub_lie_mem_layer hD ha hx))
    (neg_add_eq_sub d i ▸ F.lie_mem hf hx)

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
  have hveq (z : L) : v z = -D.adConnection a z := by
    rw [adConnection_apply, ← lie_skew a z, neg_add, neg_neg, neg_add_eq_sub]
  have hv {z : L} {i : ℤ} (hz : z ∈ F.layer i) : v z - ⁅z, f⁆ ∈ F.layer i := by
    simpa only [neg_sub', ← hveq, lie_skew] using
      neg_mem (D.adConnection_sub_lie_mem_layer hD ha hz)
  have hv' {z : L} {i : ℤ} (hz : z ∈ F.layer i) : v z ∈ F.layer (i - d) :=
    hveq z ▸ neg_mem (D.adConnection_mem_layer hD hd hf ha hz)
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
/-- If `a - f` lies in the extension of layer `0`, then on the extension of layer `i` the adjoint
connection of `δ + a` agrees with the bracket with `f` modulo the extension of layer `i`. -/
theorem _root_.Derivation.ofDerivation_adConnection_sub_lie_mem_baseChange_layer {B : Type*}
    [CommRing B] [Algebra K B] (δ : Derivation K B B) {a x : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B) {i : ℤ} (hx : x ∈ (F.layer i).baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x - ⁅(1 : B) ⊗ₜ[K] f, x⁆ ∈
      (F.layer i).baseChange B := by
  rw [← F.baseChange_layer B] at ha hx ⊢
  refine LieDerivation.adConnection_sub_lie_mem_layer _ (fun j y hy ↦ ?_) ha hx
  rw [LieFiltration.baseChange_layer] at hy ⊢
  exact Lie.Derivation.ofDerivation_mem_baseChange δ hy

omit [Algebra ℚ K] in
/-- If `f` lies in layer `-d`, for `d ≥ 0`, and `a - f` in the extension of layer `0`, then the
adjoint connection of `δ + a` maps the extension of layer `i` into that of layer `i - d`. -/
theorem _root_.Derivation.ofDerivation_adConnection_mem_baseChange_layer {B : Type*} [CommRing B]
    [Algebra K B] (δ : Derivation K B B) (hd : 0 ≤ d) (hf : f ∈ F.layer (-d)) {a x : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B) {i : ℤ} (hx : x ∈ (F.layer i).baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈ (F.layer (i - d)).baseChange B := by
  rw [← F.baseChange_layer B] at ha hx ⊢
  refine LieDerivation.adConnection_mem_layer _ (fun j y hy ↦ ?_) hd ?_ ha hx
  · rw [LieFiltration.baseChange_layer] at hy ⊢
    exact Lie.Derivation.ofDerivation_mem_baseChange δ hy
  · rw [LieFiltration.baseChange_layer]
    exact Submodule.tmul_mem_baseChange_of_mem _ hf

omit [Algebra ℚ K] in
/-- **Infinitesimal gauge transformations move small perturbations into layer `0`.** Let `F` be a
filtration of `𝔤` with a full layer, and let `δ` be a derivation of a commutative `K`-algebra `B`
which preserves the ideal `J`. Suppose that `a` in `B ⊗ 𝔤` is such that, for `i < 0`, every `x` in
the extension of layer `i` is moved into the extension of layer `i + 1` by adding `⁅y, a⁆` for some
`y` in the extension of layer `i + 1`. Then every `u` in `J • (B ⊗ 𝔤)` is moved into the extension
of layer `0` by adding `⁅y, a⁆ - y′` for some `y` in `J • (B ⊗ 𝔤)`, where `y′` is the derivative of
`y` along `δ`. -/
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
    fun i hi _ hb ↦ Submodule.exists_mem_baseChange_add_lie_mem (hsurj i hi) hb,
    fun _ hy hyV ↦ Submodule.eq_zero_of_mem_baseChange_of_lie_mem hinj hy hyV⟩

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

end BaseChange

end TauCeti
