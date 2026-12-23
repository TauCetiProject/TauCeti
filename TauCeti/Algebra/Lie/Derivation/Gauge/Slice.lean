/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
public import TauCeti.Algebra.Lie.Filtration.Operations
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule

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
* `LieDerivation.expGauge_sub_mem_layer_zero_iff`: a gauge transformation by `exp x`, for `x` in
  layer `d`, preserves the connections `D + a` with `a - f` in layer `0`.
* `LieDerivation.existsUnique_mem_layer_expGauge_sub_mem`: the slice theorem.
* `TauCeti.expGauge_sub_mem_baseChange_layer_zero_iff` and
  `TauCeti.existsUnique_mem_baseChange_expGauge_sub_mem`: the previous two statements after
  extension of scalars to a differential algebra.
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
    induction n with
    | zero => simpa [P] using hv' hx
    | succ n ih => exact hPsucc x n ▸ F.antitone (by omega) (F.lie_mem hx ih)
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
  obtain hd | hd := le_or_gt d 0
  · -- Here `f` lies in layer `d` and commutes with itself, so `f = 0`, and layer `d` vanishes.
    have hf0 : f = 0 := hinj f (F.antitone (by omega) hf) (by simp)
    have h0 (y : L) (hy : y ∈ F.layer d) : y = 0 := hinj y hy (by simp [hf0])
    refine ⟨0, ⟨zero_mem _, ?_⟩, fun y hy ↦ h0 y hy.1⟩
    simp [h0 _ (F.antitone hd ha)]
  have hnil {x : L} (hx : x ∈ F.layer d) : IsNilpotent (LieAlgebra.ad K L x) :=
    F.isNilpotent_ad_of_mem_layer K hd hx hM hN
  -- A layer of large enough index vanishes.
  have hbot {i : ℤ} (hi : N ≤ i) {z : L} (hz : z ∈ F.layer i) : z = 0 := by
    simpa [hN] using F.antitone hi hz
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- Improve `x` one layer at a time.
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
    exact ⟨x, hx, by simpa [hbot (Int.self_le_toNat N) hb] using hxb⟩
  · rintro x y ⟨hx, hxV⟩ ⟨hy, hyV⟩
    have key (k : ℕ) : x - y ∈ F.layer (d + k) := by
      induction k with
      | zero => simpa using sub_mem hx hy
      | succ k ih =>
        have hr := D.expGauge_sub_expGauge_sub_lie_mem_layer hD hd.le hf ha hx hy (hnil hx)
          (hnil hy) (m := d + k) ih
        obtain ⟨z, hz, hrz⟩ := hsurj _ (by omega) _ hr
        have hxyz : x - y - z = 0 := by
          refine hinj _ (sub_mem (sub_mem hx hy) (F.antitone (by omega) hz)) ?_
          convert sub_mem (sub_mem hxV hyV) hrz using 1
          rw [sub_lie (x - y)]
          abel
        rw [sub_eq_zero.1 hxyz]
        exact F.antitone (by push_cast; omega) hz
    exact sub_eq_zero.1 (hbot (by omega) (key N.toNat))

end LieDerivation

namespace TauCeti

/-! ### Extension of scalars to a differential algebra -/

section BaseChange

variable {K 𝔤 : Type*} [CommRing K] [Algebra ℚ K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  {F : LieFiltration ℤ K 𝔤} {d : ℤ} {f : 𝔤}

omit [Algebra ℚ K] in
/-- The derivation `δ ⊗ 1` of `B ⊗ 𝔤` preserves the extension of scalars of every submodule. -/
private theorem ofDerivation_mem_baseChange (p : Submodule K 𝔤) {B : Type*} [CommRing B]
    [Algebra K B] (δ : Derivation K B B) {x : B ⊗[K] 𝔤} (hx : x ∈ p.baseChange B) :
    Lie.Derivation.ofDerivation 𝔤 δ x ∈ p.baseChange B := by
  simpa only [Lie.Derivation.ofDerivation_apply, LinearMap.rTensor_def, Submodule.map_id] using
    Submodule.map_mem_baseChange p δ.toLinearMap LinearMap.id hx

omit [Algebra ℚ K] in
/-- If every `b ∈ p` can be moved into `V` by adding `⁅y, f⁆` for some `y ∈ q`, then the same holds
after extension of scalars. -/
private theorem exists_mem_baseChange_add_lie_mem {p q V : Submodule K 𝔤}
    (h : ∀ b ∈ p, ∃ y ∈ q, b + ⁅y, f⁆ ∈ V) {B : Type*} [CommRing B] [Algebra K B]
    {b : B ⊗[K] 𝔤} (hb : b ∈ p.baseChange B) :
    ∃ y ∈ q.baseChange B, b + ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ V.baseChange B := by
  rw [Submodule.baseChange_eq_span] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨z, hz, rfl⟩ := hb
    obtain ⟨y, hy, hyV⟩ := h z hz
    refine ⟨1 ⊗ₜ y, Submodule.tmul_mem_baseChange_of_mem _ hy, ?_⟩
    simpa [TensorProduct.tmul_add] using Submodule.tmul_mem_baseChange_of_mem (1 : B) hyV
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add b b' _ _ hb hb' =>
    obtain ⟨y, hy, hyV⟩ := hb
    obtain ⟨y', hy', hyV'⟩ := hb'
    exact ⟨y + y', add_mem hy hy', by
      simpa only [add_lie, add_add_add_comm] using add_mem hyV hyV'⟩
  | smul c b _ hb =>
    obtain ⟨y, hy, hyV⟩ := hb
    exact ⟨c • y, Submodule.smul_mem _ c hy, by
      simpa only [smul_lie, smul_add] using Submodule.smul_mem _ c hyV⟩

omit [Algebra ℚ K] in
/-- If `z ↦ ⁅z, f⁆` is injective from `p` to `𝔤 ⧸ V`, then it stays so after extension of scalars to
a flat algebra. -/
private theorem eq_zero_of_mem_baseChange_of_lie_mem {p V : Submodule K 𝔤}
    (h : ∀ y ∈ p, ⁅y, f⁆ ∈ V → y = 0) {B : Type*} [CommRing B] [Algebra K B] [Module.Flat K B]
    {y : B ⊗[K] 𝔤} (hy : y ∈ p.baseChange B) (hyV : ⁅y, (1 : B) ⊗ₜ[K] f⁆ ∈ V.baseChange B) :
    y = 0 := by
  obtain ⟨y, rfl⟩ := hy
  let g : p →ₗ[K] 𝔤 ⧸ V :=
    V.mkQ ∘ₗ (LieAlgebra.ad K 𝔤 : 𝔤 →ₗ[K] Module.End K 𝔤).flip f ∘ₗ p.subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (h z z.property (by simpa [g] using hz))
  have key (y : B ⊗[K] p) :
      V.mkQ.lTensor B ⁅p.subtype.baseChange B y, 1 ⊗ₜ f⁆ = g.lTensor B y := by
    induction y with
    | add y y' hy hy' => simp only [map_add, add_lie, hy, hy']
    | tmul b z => simp [g]
  have hker : V.baseChange B ≤ LinearMap.ker (V.mkQ.baseChange B) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp [(Submodule.Quotient.mk_eq_zero V).2 hv]
  have hy0 : y = 0 := Module.Flat.lTensor_preserves_injective_linearMap g hg <| by
    rw [map_zero, ← key]
    exact hker hyV
  rw [hy0, map_zero]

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
    exact ofDerivation_mem_baseChange _ δ hx
  · rw [LieFiltration.baseChange_layer]
    exact Submodule.tmul_mem_baseChange_of_mem _ hf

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
  refine LieDerivation.existsUnique_mem_layer_expGauge_sub_mem _ (F.baseChange_layer_eq_top B hM)
    (F.baseChange_layer_eq_bot B hN) (fun i x hx ↦ ?_) ?_ (fun i hi b hb ↦ ?_)
    (fun y hy hyV ↦ ?_) ha
  all_goals simp only [LieFiltration.baseChange_layer] at *
  · exact ofDerivation_mem_baseChange _ δ hx
  · exact Submodule.tmul_mem_baseChange_of_mem _ hf
  · exact exists_mem_baseChange_add_lie_mem (hsurj i hi) hb
  · exact eq_zero_of_mem_baseChange_of_lie_mem hinj hy hyV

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
