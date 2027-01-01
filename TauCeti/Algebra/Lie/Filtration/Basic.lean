/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.Basic

/-!
# Descending Lie algebra filtrations

A `TauCeti.LieFiltration` is a descending family of submodules with additive bracket degrees,
the Lie-algebra analogue of the group filtrations in Green–Tao–Ziegler,
*An inverse theorem for the Gowers U^{s+1}[N]-norm*, Definition 6.8.
`TauCeti.LieFiltration.layerLieIdeal` identifies each layer as a `LieIdeal`
when degree zero is full.
`TauCeti.LieFiltration.layerLieSubalgebra` identifies each layer of nonnegative index as a
`LieSubalgebra`.
`TauCeti.LieFiltration.strictUpperLayer` sums the layers strictly above an index.
When left addition preserves strict inequalities on indices and the positive layers span
the algebra, a layer with vanishing strict upper layer is central
(`TauCeti.LieFiltration.layer_le_center_of_strictUpperLayer_eq_bot`).
For natural-number indices with a full degree-one layer, `TauCeti.LieFiltration.lie_mem_succ`
gives the successor bound, and `TauCeti.LieFiltration.layer_le_center_of_layer_succ_eq_bot`
puts a layer with zero successor in `LieAlgebra.center`.
`TauCeti.LieFiltration.lowerCentral` packages `LieModule.lowerCentralSeries` as a
filtration with full layers in degrees zero and one, using `TauCeti.lie_lowerCentralSeries_le`.
`TauCeti.LieFiltration.lowerCentral_layer_le` shows it is termwise least among
filtrations with a full degree-one layer, so that a filtration with a full degree-one layer and
`F.layer (s + 1) = ⊥` makes the Lie algebra nilpotent of class at most `s`
(`TauCeti.LieFiltration.lowerCentralSeries_eq_bot_of_layer_eq_bot`).
In a filtration indexed by `ℤ` with a full and a vanishing layer, the elements of the layers of
positive index are `ad`-nilpotent (`TauCeti.LieFiltration.isNilpotent_ad_of_mem_layer`), and the Lie
subalgebras contained in such a layer are nilpotent
(`TauCeti.LieFiltration.isNilpotent_of_forall_mem_layer`).
-/

public section

namespace TauCeti

/-- An indexed family of submodules, antitone in the index, whose bracket adds indices.
No layer is required to be the whole Lie algebra. -/
@[ext]
structure LieFiltration (I R L : Type*) [Preorder I] [Add I] [CommRing R] [LieRing L]
    [LieAlgebra R L] where
  /-- The submodule at each index. -/
  layer : I → Submodule R L
  /-- A larger index gives a smaller layer. -/
  antitone : Antitone layer
  /-- The bracket of elements from two layers belongs to the layer at the sum of the indices. -/
  lie_mem : ∀ {i j : I} {x y : L}, x ∈ layer i → y ∈ layer j → ⁅x, y⁆ ∈ layer (i + j)

namespace LieFiltration

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The lower central series as a `LieFiltration`: layer `n` is the underlying submodule
of `LieModule.lowerCentralSeries R L L (n - 1)`, so both initial layers are full. -/
def lowerCentral (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : LieFiltration ℕ R L where
  layer n := (LieModule.lowerCentralSeries R L L (n - 1)).toSubmodule
  antitone i j hij :=
    have hindex : i - 1 ≤ j - 1 := Nat.sub_le_sub_right hij 1
    (LieSubmodule.toSubmodule_le_toSubmodule _ _).2
      (LieModule.antitone_lowerCentralSeries R L L hindex)
  lie_mem {i j x y} hx hy :=
    have hindex := (by omega : i + j - 1 ≤ (i - 1) + (j - 1) + 1)
    have hbracket : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries R L L ((i - 1) + (j - 1) + 1) :=
      lie_lowerCentralSeries_le L (i - 1) (j - 1) (LieSubmodule.lie_mem_lie
        ((LieSubmodule.mem_toSubmodule _).mp hx) ((LieSubmodule.mem_toSubmodule _).mp hy))
    (LieSubmodule.mem_toSubmodule _).mpr
      (LieModule.antitone_lowerCentralSeries R L L hindex hbracket)

/-- Layer `n` of the lower central filtration is the underlying submodule of the
`(n - 1)`-st term of `LieModule.lowerCentralSeries`. -/
@[simp low] theorem lowerCentral_layer_eq_toSubmodule (n : ℕ) :
    (lowerCentral R L).layer n = (LieModule.lowerCentralSeries R L L (n - 1)).toSubmodule := by
  rfl

/-- The degree-zero layer of the lower central filtration is the whole Lie algebra. -/
@[simp] theorem lowerCentral_layer_zero : (lowerCentral R L).layer 0 = ⊤ := by
  rw [lowerCentral_layer_eq_toSubmodule]
  simp only [Nat.zero_sub, LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]

/-- The degree-one layer of the lower central filtration is the whole Lie algebra. -/
@[simp] theorem lowerCentral_layer_one : (lowerCentral R L).layer 1 = ⊤ := by
  rw [lowerCentral_layer_eq_toSubmodule]
  simp only [Nat.sub_self, LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]

/-- If the degree-zero layer is the whole algebra, bracketing any `x` with an element
of a layer stays in that layer. -/
theorem lie_mem_of_layer_zero_eq_top {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤)
    {i : I} (x : L) {y : L} (hy : y ∈ F.layer i) : ⁅x, y⁆ ∈ F.layer i := by
  have hx : x ∈ F.layer 0 := h0.symm ▸ Submodule.mem_top
  have hxy : ⁅x, y⁆ ∈ F.layer (0 + i) := F.lie_mem hx hy
  rwa [zero_add] at hxy

/-- The ideal with underlying submodule `F.layer i` when the degree-zero layer
is the whole algebra. -/
def layerLieIdeal {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤) (i : I) : LieIdeal R L where
  toSubmodule := F.layer i
  lie_mem := fun {x _} hy ↦ F.lie_mem_of_layer_zero_eq_top h0 x hy

/-- The underlying submodule of `layerLieIdeal` is the corresponding filtration layer. -/
@[simp] theorem layerLieIdeal_toSubmodule {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤) (i : I) :
    (F.layerLieIdeal h0 i).toSubmodule = F.layer i := (rfl)

/-- Membership in `layerLieIdeal` is membership in the corresponding filtration layer. -/
@[simp] theorem mem_layerLieIdeal_iff {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤) (i : I) {x : L} :
    x ∈ F.layerLieIdeal h0 i ↔ x ∈ F.layer i := by
  rw [← LieSubmodule.mem_toSubmodule, layerLieIdeal_toSubmodule]

/-- A layer of nonnegative index, as a Lie subalgebra. -/
def layerLieSubalgebra {I : Type*} [Preorder I] [AddZeroClass I] [AddLeftMono I]
    (F : LieFiltration I R L) (i : I) (hi : 0 ≤ i) : LieSubalgebra R L where
  toSubmodule := F.layer i
  lie_mem' hx hy := F.antitone (le_add_of_nonneg_right hi) (F.lie_mem hx hy)

/-- The underlying submodule of `layerLieSubalgebra` is the corresponding filtration layer. -/
@[simp] theorem layerLieSubalgebra_toSubmodule {I : Type*} [Preorder I] [AddZeroClass I]
    [AddLeftMono I] (F : LieFiltration I R L) (i : I) (hi : 0 ≤ i) :
    (F.layerLieSubalgebra i hi).toSubmodule = F.layer i := (rfl)

/-- Membership in `layerLieSubalgebra` is membership in the corresponding filtration layer. -/
@[simp] theorem mem_layerLieSubalgebra_iff {I : Type*} [Preorder I] [AddZeroClass I]
    [AddLeftMono I] (F : LieFiltration I R L) (i : I) (hi : 0 ≤ i) {x : L} :
    x ∈ F.layerLieSubalgebra i hi ↔ x ∈ F.layer i := by
  rw [← LieSubalgebra.mem_toSubmodule, layerLieSubalgebra_toSubmodule]

/-- Changing `a` by an element of layer `0` changes `⁅y, a⁆`, for `y` in layer `j`, by an element of
layer `j`. So it does not affect whether `x + ⁅y, a⁆` lies in a layer `i ≤ j`. -/
theorem add_lie_mem_layer_iff_of_sub_mem {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) {i j : I} (hij : i ≤ j) {x y a a' : L} (hy : y ∈ F.layer j)
    (ha : a' - a ∈ F.layer 0) : x + ⁅y, a'⁆ ∈ F.layer i ↔ x + ⁅y, a⁆ ∈ F.layer i := by
  have h : ⁅y, a' - a⁆ ∈ F.layer i := F.antitone hij (add_zero j ▸ F.lie_mem hy ha)
  rw [← add_sub_cancel a a', lie_add, ← add_assoc, Submodule.add_mem_iff_left _ h]

/-- If `x` lies in layer `i` and `y` in layer `j`, then `(ad x) ^ n y` lies in layer
`n • i + j`. -/
theorem ad_pow_apply_mem_layer {I : Type*} [Preorder I] [AddMonoid I] (F : LieFiltration I R L)
    {i j : I} {x y : L} (hx : x ∈ F.layer i) (hy : y ∈ F.layer j) (n : ℕ) :
    (LieAlgebra.ad R L x ^ n) y ∈ F.layer (n • i + j) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, succ_nsmul', add_assoc]
    exact F.lie_mem hx ih

/-- If layer `j` is the whole algebra and layer `k` vanishes, then every `x` in layer `i` satisfies
`(ad x) ^ n = 0` as soon as `k ≤ n • i + j`. -/
theorem ad_pow_eq_zero_of_mem_layer {I : Type*} [Preorder I] [AddMonoid I]
    (F : LieFiltration I R L) {i j k : I} {x : L} (hx : x ∈ F.layer i) (hj : F.layer j = ⊤)
    (hk : F.layer k = ⊥) {n : ℕ} (hn : k ≤ n • i + j) : LieAlgebra.ad R L x ^ n = 0 := by
  ext y
  have h := F.antitone hn (F.ad_pow_apply_mem_layer hx (hj ▸ Submodule.mem_top (x := y)) n)
  rwa [hk, Submodule.mem_bot] at h

/-- In a filtration indexed by `ℤ` that has a full and a vanishing layer, every element of a layer
of positive index is `ad`-nilpotent, over every base ring `S` of the Lie algebra. -/
theorem isNilpotent_ad_of_mem_layer (S : Type*) [CommRing S] [LieAlgebra S L]
    (F : LieFiltration ℤ R L) {i j k : ℤ} (hi : 0 < i) {x : L} (hx : x ∈ F.layer i)
    (hj : F.layer j = ⊤) (hk : F.layer k = ⊥) : IsNilpotent (LieAlgebra.ad S L x) := by
  refine ⟨(k - j).toNat, LinearMap.ext fun y ↦ ?_⟩
  rw [ad_pow_apply_eq_ad_pow_apply S R, F.ad_pow_eq_zero_of_mem_layer hx hj hk ?_,
    LinearMap.zero_apply, LinearMap.zero_apply]
  rw [nsmul_eq_mul]
  nlinarith [Int.self_le_toNat (k - j)]

/-- A natural-number filtration whose degree-one layer is the whole algebra also has a full
degree-zero layer, so `layerLieIdeal` applies to it. -/
theorem layer_zero_eq_top_of_layer_one_eq_top (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤) :
    F.layer 0 = ⊤ :=
  top_le_iff.mp (h1 ▸ F.antitone (Nat.zero_le 1))

/-- When the degree-one term is the whole algebra, the Lie bracket `⁅x, y⁆` with any `x`
sends each layer into its successor. -/
theorem lie_mem_succ (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤)
    {i : ℕ} (x : L) {y : L} (hy : y ∈ F.layer i) : ⁅x, y⁆ ∈ F.layer (i + 1) := by
  have hx : x ∈ F.layer 1 := h1.symm ▸ Submodule.mem_top
  have hxy : ⁅x, y⁆ ∈ F.layer (1 + i) := F.lie_mem hx hy
  rwa [Nat.add_comm] at hxy

/-- The lower central filtration is contained termwise in any natural-number filtration
whose degree-one layer is the whole Lie algebra. -/
theorem lowerCentral_layer_le (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤)
    (n : ℕ) : (lowerCentral R L).layer n ≤ F.layer n := by
  induction n with
  | zero =>
    rw [lowerCentral_layer_zero, ← h1]
    exact F.antitone (Nat.zero_le 1)
  | succ n ih =>
    cases n with
    | zero =>
      rw [lowerCentral_layer_one, h1]
    | succ k =>
      rw [lowerCentral_layer_eq_toSubmodule, Nat.succ_sub_one]
      refine toSubmodule_lowerCentralSeries_succ_le fun x y hy => ?_
      apply F.lie_mem_succ h1 x
      apply ih
      rwa [lowerCentral_layer_eq_toSubmodule, Nat.succ_sub_one, LieSubmodule.mem_toSubmodule]

/-- A filtration with a full degree-one layer and `F.layer (s + 1) = ⊥` forces the
Lie algebra to have nilpotency class at most `s`: the `s`-th term of the (zero-based)
lower central series vanishes. -/
theorem lowerCentralSeries_eq_bot_of_layer_eq_bot (F : LieFiltration ℕ R L)
    (h1 : F.layer 1 = ⊤) {s : ℕ} (hs : F.layer (s + 1) = ⊥) :
    LieModule.lowerCentralSeries R L L s = ⊥ := by
  have h := F.lowerCentral_layer_le h1 (s + 1)
  rw [lowerCentral_layer_eq_toSubmodule, Nat.add_sub_cancel, hs, le_bot_iff] at h
  exact (LieSubmodule.toSubmodule_eq_bot _).mp h

/-- A filtration with a full degree-one layer and a vanishing layer makes the Lie algebra
nilpotent. -/
theorem isNilpotent_of_layer_eq_bot (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤) {s : ℕ}
    (hs : F.layer (s + 1) = ⊥) : LieRing.IsNilpotent L :=
  (LieModule.isNilpotent_iff R L L).mpr ⟨s, F.lowerCentralSeries_eq_bot_of_layer_eq_bot h1 hs⟩

/-- In a filtration indexed by `ℤ` that has a vanishing layer, every Lie subalgebra contained in a
layer of positive index is nilpotent. The subalgebra may be over another base ring. -/
theorem isNilpotent_of_forall_mem_layer {S : Type*} [CommRing S] [LieAlgebra S L]
    (F : LieFiltration ℤ R L) {H : LieSubalgebra S L} {i k : ℤ} (hi : 0 < i)
    (hH : ∀ x ∈ H, x ∈ F.layer i) (hk : F.layer k = ⊥) : LieRing.IsNilpotent H := by
  -- The layers `n • i` filter `H`, regarded as a Lie algebra over `ℤ`.
  let G : LieFiltration ℕ ℤ H :=
    { layer n := ((F.layer (n • i)).toAddSubgroup.comap
        H.toSubmodule.toAddSubgroup.subtype).toIntSubmodule
      antitone _ _ hmn _ hx := F.antitone (nsmul_le_nsmul_left hi.le hmn) hx
      lie_mem {m n} _ _ hx hy := (add_nsmul i m n).symm ▸ F.lie_mem hx hy }
  have hG {n : ℕ} {x : H} : x ∈ G.layer n ↔ (x : L) ∈ F.layer (n • i) := .rfl
  refine G.isNilpotent_of_layer_eq_bot (s := k.toNat) ?_ ?_
  · exact Submodule.eq_top_iff'.2 fun x ↦ hG.2 (by rw [one_nsmul]; exact hH x x.property)
  · refine (Submodule.eq_bot_iff _).2 fun x hx ↦ Subtype.ext ?_
    have h := F.antitone (?_ : k ≤ (k.toNat + 1) • i) (hG.1 hx)
    · simpa [hk] using h
    · rw [nsmul_eq_mul]
      push_cast
      nlinarith [Int.self_le_toNat k]

/-- When the degree-one layer is the whole algebra and `F.layer (s + 1) = ⊥`,
the layer `F.layer s` lies in `LieAlgebra.center`. -/
theorem layer_le_center_of_layer_succ_eq_bot (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤)
    {s : ℕ} (hs : F.layer (s + 1) = ⊥) : F.layer s ≤ (LieAlgebra.center R L).toSubmodule := by
  intro y hy
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro x
  have hxy : ⁅x, y⁆ ∈ F.layer (s + 1) := F.lie_mem_succ h1 x hy
  rw [hs, Submodule.mem_bot] at hxy
  exact hxy

section StrictUpperLayer

variable {I : Type*} [Preorder I] [Add I] (F : LieFiltration I R L)

/-- The sum of the layers strictly above `a`. -/
def strictUpperLayer (a : I) : Submodule R L :=
  ⨆ b > a, F.layer b

/-- The strict upper layer as a supremum over all larger indices. -/
theorem strictUpperLayer_eq_iSup (a : I) :
    F.strictUpperLayer a = ⨆ b > a, F.layer b := (rfl)

/-- Each layer strictly above the index contributes to its strict upper layer. -/
theorem layer_le_strictUpperLayer {a b : I} (h : a < b) :
    F.layer b ≤ F.strictUpperLayer a :=
  le_iSup₂_of_le b h le_rfl

/-- Membership amounts to belonging to every submodule containing all higher layers. -/
theorem mem_strictUpperLayer_iff {a : I} {x : L} :
    x ∈ F.strictUpperLayer a ↔ ∀ N : Submodule R L, (∀ b > a, F.layer b ≤ N) → x ∈ N := by
  simp only [strictUpperLayer_eq_iSup, Submodule.mem_iSup, iSup_le_iff]

/-- The strict upper layer is contained in the original layer. -/
theorem strictUpperLayer_le (a : I) : F.strictUpperLayer a ≤ F.layer a := by
  rw [strictUpperLayer_eq_iSup]
  exact iSup₂_le fun _ h ↦ F.antitone h.le

/-- The strict upper layer vanishes precisely when all strictly larger layers vanish. -/
@[simp] theorem strictUpperLayer_eq_bot_iff {a : I} :
    F.strictUpperLayer a = ⊥ ↔ ∀ b > a, F.layer b = ⊥ := by
  simp only [strictUpperLayer_eq_iSup, iSup_eq_bot]

/-- At a maximal index of any set supporting the filtration the strict upper layer vanishes. -/
theorem strictUpperLayer_eq_bot_of_maximal {J : Set I}
    (hJ : ∀ b ∉ J, F.layer b = ⊥) {a : I} (ha : Maximal (· ∈ J) a) :
    F.strictUpperLayer a = ⊥ :=
  F.strictUpperLayer_eq_bot_iff.mpr fun b hb ↦ hJ b (ha.not_prop_of_gt hb)

variable {a b : I} {x y : L}

/-- Bracketing with a layer translates the index of the strict upper layer. -/
theorem lie_mem_strictUpperLayer_add [AddLeftStrictMono I]
    (hx : x ∈ F.layer b) (hy : y ∈ F.strictUpperLayer a) :
    ⁅x, y⁆ ∈ F.strictUpperLayer (b + a) := by
  refine F.mem_strictUpperLayer_iff.mp hy
    ((F.strictUpperLayer (b + a)).comap (LieAlgebra.ad R L x)) fun c hc z hz ↦ ?_
  rw [Submodule.mem_comap, LieAlgebra.ad_apply]
  exact F.layer_le_strictUpperLayer (add_lt_add_right hc b) (F.lie_mem hx hz)

end StrictUpperLayer

section Positive

variable {I : Type*} [Preorder I] [AddZeroClass I] (F : LieFiltration I R L)
  {a b : I} {x y : L}

/-- A bracket with an element of positive degree raises the layer strictly. -/
theorem lie_mem_strictUpperLayer [AddRightStrictMono I] (hb : 0 < b)
    (hx : x ∈ F.layer b) (hy : y ∈ F.layer a) : ⁅x, y⁆ ∈ F.strictUpperLayer a :=
  F.layer_le_strictUpperLayer (lt_add_of_pos_left a hb) (F.lie_mem hx hy)

/-- A maximal layer is central if left addition preserves strict inequalities on indices
and the positive layers span the whole algebra. -/
theorem layer_le_center_of_strictUpperLayer_eq_bot [AddLeftStrictMono I]
    (hpos : F.strictUpperLayer 0 = ⊤)
    (ha : F.strictUpperLayer a = ⊥) :
    F.layer a ≤ (LieAlgebra.center R L).toSubmodule := by
  intro y hy
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro x
  have hx : x ∈ F.strictUpperLayer 0 := by
    rw [hpos]
    exact Submodule.mem_top
  have hyx := F.lie_mem_strictUpperLayer_add hy hx
  rw [add_zero, ha, Submodule.mem_bot] at hyx
  rw [← lie_skew, hyx, neg_zero]

end Positive

/-- When zero is least, the strict upper layer at zero sums all nonzero layers. -/
theorem strictUpperLayer_zero {I : Type*} [PartialOrder I] [Add I] [Zero I] [IsBotZeroClass I]
    (F : LieFiltration I R L) :
    F.strictUpperLayer 0 = ⨆ b : I, ⨆ _ : b ≠ 0, F.layer b := by
  simp only [strictUpperLayer_eq_iSup, pos_iff_ne_zero]

end LieFiltration

end TauCeti
