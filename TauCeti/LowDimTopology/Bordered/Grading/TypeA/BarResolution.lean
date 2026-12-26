/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.BarResolution.Normalized
public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Gradings of bar resolutions of type `A` modules

Let `A` be a differential algebra graded by a group `G`, with a differential of central degree `l`
(`λ⁻¹` in the bordered algebras of Lipshitz, Ozsváth and Thurston), and let `M` be an `A∞` right
module over `A` graded by a `G`-set `S` (`TauCeti.UngradedAInfinityRightModule.IsGraded`). This file
grades the bar resolution `B M` and its normalized quotient by the same `G`-set `S`, and shows that
the comparison of `M` with them is homogeneous.

For `m` of degree `s` and entries `aᵢ` of degrees `gᵢ`, the generator `[m | a₀ | … | aₙ]` has degree
`s · l^{-n} g₀ ⋯ gₙ`, where the right action is written `s · g = g⁻¹ • s`: every entry before the
coefficient `aₙ` contributes a factor `l⁻¹ = λ`. This makes the section
`s_{n+1}(m, a₁, …, aₙ) = [m | a₁ | … | aₙ | 1]` homogeneous of degree `1`. With it

* `B M` is a graded differential module, with differential of degree `l`
  (`TauCeti.UngradedAInfinityRightModule.IsGraded.barResolution`), and
* the section and the augmentation are homogeneous of degree `1`, and so is the homotopy between
  their composite and the identity, in the sense of
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous`.

The graded parts of the normalized bar resolution are the images of those of `B M`, and the same
statements hold for it. As elsewhere for these gradings, the parts are not assumed to be
independent; they span `B M` when the parts of `A` and of `M` do
(`TauCeti.UngradedBarCarrier.iSup_gradedPart`).

## Main definitions

* `TauCeti.UngradedBarCarrier.gradedPart`: the graded parts of the bar resolution.
* `TauCeti.UngradedAInfinityRightModule.normalizedBarGradedPart`: those of the normalized bar
  resolution.

## Main results

* `TauCeti.UngradedAInfinityRightModule.IsGraded.barResolution` and
  `TauCeti.UngradedAInfinityRightModule.IsGraded.normalizedBarResolution`: the bar resolutions of a
  graded module are graded.
* `TauCeti.UngradedAInfinityRightModule.isHomogeneous_normalizedBarSection`,
  `TauCeti.UngradedAInfinityRightModule.IsGraded.isHomogeneous_normalizedBarAugmentation` and
  `TauCeti.UngradedAInfinityRightModule.isHomogeneous_normalizedBarHomotopy`: the comparison of a
  graded module with its normalized bar resolution is homogeneous of degree `1`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of `A∞` modules by `G`-sets, with `m_{n+1}` of degree `λ^{n-1}`).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {G : Type*} [Group G]
  {M : Type*} [AddCommGroup M] [Module R M] {S : Type*} [MulAction G S]

/-! ### The graded parts of the bar resolution -/

namespace UngradedBarCarrier

/-- The part **of degree `s`** of the bar resolution of a module `M` graded by the `G`-set `S`: the
span of the generators `[m | a₀ | … | aₙ]` with `m` of degree `t` and entries `aᵢ` of degrees `gᵢ`
such that `s = t · l^{-n} g₀ ⋯ gₙ`, where `t · g = g⁻¹ • t`. Here `l` is the degree of the
differentials. -/
def gradedPart (Ag : G → Submodule R A) (Mg : S → Submodule R M) (l : G) (s : S) :
    Submodule R (UngradedBarCarrier R A M) :=
  Submodule.span R {x | ∃ (n : ℕ) (g : Fin (n + 1) → G) (a : Fin (n + 1) → A) (t : S) (m : M),
    (∀ i, a i ∈ Ag (g i)) ∧ m ∈ Mg t ∧ (List.ofFn g).prod⁻¹ • l ^ n • t = s ∧
      gen R A M (n + 1) a m = x}

variable {Ag : G → Submodule R A} {Mg : S → Submodule R M} {l : G}

/-- The part of degree `s` of the bar resolution is contained in a submodule `W` exactly when `W`
contains the homogeneous generators of degree `s`. -/
theorem gradedPart_le_iff {s : S} {W : Submodule R (UngradedBarCarrier R A M)} :
    gradedPart Ag Mg l s ≤ W ↔
      ∀ (n : ℕ) (g : Fin (n + 1) → G) (a : Fin (n + 1) → A) (t : S) (m : M),
        (∀ i, a i ∈ Ag (g i)) → m ∈ Mg t → (List.ofFn g).prod⁻¹ • l ^ n • t = s →
          gen R A M (n + 1) a m ∈ W := by
  rw [gradedPart, Submodule.span_le]
  exact ⟨fun h n g a t m ha hm hs ↦ h ⟨n, g, a, t, m, ha, hm, hs, rfl⟩,
    fun h _ ⟨n, g, a, t, m, ha, hm, hs, hx⟩ ↦ hx ▸ h n g a t m ha hm hs⟩

/-- The degree of a generator `[m | a₀ | … | aₙ₋₁]` of the bar resolution with `n` entries. The
generator of the empty word is zero, so the statement holds for `n = 0` as well. -/
theorem gen_mem_gradedPart {n : ℕ} {g : Fin n → G} {a : Fin n → A} {t : S} {m : M}
    (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg t) :
    gen R A M n a m ∈ gradedPart Ag Mg l ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • t) := by
  cases n with
  | zero =>
    rw [gen_zero, _root_.zero_apply, LinearMap.zero_apply]
    exact zero_mem _
  | succ n =>
    refine Submodule.subset_span ⟨n, g, a, t, m, ha, hm, ?_, rfl⟩
    simp

/-- The right action of `A` on the bar resolution is graded. -/
theorem op_smul_mem_gradedPart
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h)) {s : S} {g : G}
    {x : UngradedBarCarrier R A M} {c : A} (hx : x ∈ gradedPart Ag Mg l s) (hc : c ∈ Ag g) :
    op c • x ∈ gradedPart Ag Mg l (g⁻¹ • s) := by
  refine (gradedPart_le_iff (W := (gradedPart Ag Mg l (g⁻¹ • s)).comap
    (Algebra.lsmul R R (UngradedBarCarrier R A M) (op c)))).2 (fun n h a t m ha hm hs ↦ ?_) hx
  rw [Submodule.mem_comap, Algebra.lsmul_coe]
  beta_reduce
  rw [op_smul_gen]
  have := gen_mem_gradedPart (Ag := Ag) (Mg := Mg) (l := l)
    (g := Function.update h (Fin.last n) (h (Fin.last n) * g))
    (a := Function.update a (Fin.last n) (a (Fin.last n) * c)) (fun i ↦ ?_) hm
  · rwa [List.prod_ofFn_update_last_mul, mul_inv_rev, mul_smul, Nat.cast_succ,
      add_sub_cancel_right, zpow_natCast, hs] at this
  · rcases eq_or_ne i (Fin.last n) with rfl | hi
    · simpa using hA (ha _) hc
    · simpa [hi] using ha i

/-- When the graded parts of `A` and of `M` span them, those of the bar resolution span it. -/
theorem iSup_gradedPart (hA : ⨆ g, Ag g = ⊤) (hM : ⨆ s, Mg s = ⊤) (l : G) :
    ⨆ s, gradedPart Ag Mg l s = ⊤ := by
  set W := ⨆ s, gradedPart Ag Mg l s
  -- It suffices that `W` contains every generator.
  suffices h : ∀ (n : ℕ) (a : Fin (n + 1) → A) (m : M), gen R A M (n + 1) a m ∈ W by
    rw [← W.ker_mkQ, LinearMap.ker_eq_top]
    exact hom_ext fun n a m ↦ by simpa using h n a m
  intro n a m
  -- By linearity, the module entry may be taken homogeneous.
  suffices h : ⨆ s, Mg s ≤ W.comap (gen R A M (n + 1) a) from h (hM ▸ Submodule.mem_top)
  refine iSup_le fun t m hm ↦ ?_
  -- By multilinearity, so may the entries in `A`.
  have hs : Submodule.span R (⋃ g, (Ag g : Set A)) = ⊤ := by rw [← Submodule.iSup_eq_span, hA]
  have h := ((LinearMap.applyₗ m).compMultilinearMap (gen R A M (n + 1))).map_mem_span_image_pi
    (fun _ ↦ ⋃ g, (Ag g : Set A)) (m := a) fun _ ↦ hs ▸ Submodule.mem_top
  refine (Submodule.span_le (p := W)).2 ?_ h
  rintro _ ⟨b, hb, rfl⟩
  choose g hg using fun i ↦ Set.mem_iUnion.1 (hb i (Set.mem_univ i))
  exact Submodule.mem_iSup_of_mem _ (gen_mem_gradedPart hg hm)

end UngradedBarCarrier

namespace UngradedAInfinityRightModule

open UngradedBarCarrier

variable {Ag : G → Submodule R A} {Mg : S → Submodule R M} {d : A →ₗ[R] A}
  {Mm : UngradedAInfinityRightModule d M}

/-! ### The bar resolution of a graded module -/

/-- Applying `d` to one entry of a homogeneous word multiplies its degree by the central degree of
`d`. -/
private theorem prod_ofFn_update_mul {n : ℕ} (l : Subgroup.center G) (g : Fin n → G) (i : Fin n) :
    (List.ofFn (Function.update g i (l * g i))).prod = l * (List.ofFn g).prod := by
  have h := List.prod_ofFn_zpow_mul (z := (l : G)) (x := g)
    (fun j ↦ Subgroup.mem_center_iff.mp l.property (g j)) (Pi.single i 1)
  rw [Finset.sum_pi_single' i (1 : ℤ), ite_eq_left (Finset.mem_univ i), zpow_one] at h
  rw [← h]
  congr 2
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- The degree of a word split in two: the central powers of `l` collect. -/
private theorem inv_smul_zpow_smul_inv_smul_zpow_smul (l : Subgroup.center G) (P Q : G) (i j : ℤ)
    (t : S) :
    Q⁻¹ • (l : G) ^ i • P⁻¹ • (l : G) ^ j • t = (P * Q)⁻¹ • (l : G) ^ (i + j) • t := by
  have h : (l : G) ^ i * P⁻¹ = P⁻¹ * (l : G) ^ i := by
    rw [← Subgroup.coe_zpow]
    exact (Subgroup.mem_center_iff.mp (l ^ i).property P⁻¹).symm
  rw [smul_smul ((l : G) ^ i), h, zpow_add, mul_inv_rev]
  simp only [mul_smul]

/-- Multiplying two adjacent entries of a homogeneous word gives a homogeneous word. -/
private theorem contractNth_mem
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h)) {n : ℕ}
    {g : Fin (n + 1) → G} {a : Fin (n + 1) → A} (ha : ∀ i, a i ∈ Ag (g i)) (i j : Fin n) :
    Fin.contractNth i.castSucc (· * ·) a j ∈ Ag (Fin.contractNth i.castSucc (· * ·) g j) := by
  rcases lt_trichotomy (j : ℕ) i with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
    exact ha _
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.contractNth_apply_of_eq _ _ _ _ h]
    exact hA (ha _) (ha _)
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]
    exact ha _

/-- **The differential of the bar resolution has degree `l`** when `M` is graded and the
differential of `A` has central degree `l`. -/
theorem IsGraded.barDifferential_mem_gradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hd : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) {s : S} {x : UngradedBarCarrier R A M}
    (hx : x ∈ gradedPart Ag Mg l s) :
    Mm.barDifferential x ∈ gradedPart Ag Mg l ((l : G)⁻¹ • s) := by
  refine (gradedPart_le_iff (W := (gradedPart Ag Mg l ((l : G)⁻¹ • s)).comap
    Mm.barDifferential)).2 (fun n g a t m ha hm hs ↦ ?_) hx
  have hs' : (l : G)⁻¹ • s = (List.ofFn g).prod⁻¹ • (l : G) ^ ((n : ℤ) - 1) • t := by
    have := inv_smul_zpow_smul_inv_smul_zpow_smul l (List.ofFn g).prod 1 (-1) n t
    rw [inv_one, one_smul, mul_one, zpow_neg_one, zpow_natCast, hs] at this
    rw [this, neg_add_eq_sub]
  rw [Submodule.mem_comap, barDifferential_gen, UngradedAInfinityRightModuleHom.relation_apply,
    hs']
  refine add_mem (add_mem (add_mem (sum_mem fun k _ ↦ ?_) (sum_mem fun k _ ↦ ?_)) ?_) ?_
  · -- An operation of `M` applied to an initial part of the word.
    have hk := k.isLt
    convert gen_mem_gradedPart (Ag := Ag) (Mg := Mg) (l := (l : G))
      (g := fun i : Fin (n + 1 - k) ↦ g ⟨k + i, by have := i.isLt; omega⟩) (fun i ↦ ha _)
      (hMm.act_mem (g := fun i : Fin k ↦ g ⟨i, by have := i.isLt; omega⟩) (fun i ↦ ha _) hm)
      using 1
    rw [inv_smul_zpow_smul_inv_smul_zpow_smul, List.prod_ofFn_mul_prod_ofFn (by omega) g,
      show ((n + 1 - (k : ℕ) : ℕ) : ℤ) - 1 + ((k : ℕ) - 1) = (n : ℤ) - 1 by omega]
  · -- The target carries the zero structure.
    rw [UngradedAInfinityRightModule.zero_act, Pi.zero_apply, _root_.zero_apply,
      LinearMap.zero_apply]
    exact zero_mem _
  · -- The differential of an entry.
    rw [ungradedStasheffDiff_apply]
    refine sum_mem fun i _ ↦ ?_
    convert gen_mem_gradedPart (Ag := Ag) (Mg := Mg) (l := (l : G))
      (g := Function.update g i (l * g i)) (fun j ↦ ?_) hm using 1
    · rw [prod_ofFn_update_mul, mul_inv_rev, mul_smul]
      have := inv_smul_zpow_smul_inv_smul_zpow_smul l 1 (List.ofFn g).prod (-1) n t
      rw [inv_one, one_smul, one_mul, zpow_neg_one, neg_add_eq_sub] at this
      rw [← this]
      simp
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hd (ha j)
      · simpa [hj] using ha j
  · -- The product of two adjacent entries.
    rw [ungradedStasheffMul_succ_apply]
    refine sum_mem fun i _ ↦ ?_
    convert gen_mem_gradedPart (Ag := Ag) (Mg := Mg) (l := (l : G))
      (g := Fin.contractNth i.castSucc (· * ·) g) (fun j ↦ ?_) hm using 1
    · rw [List.prod_ofFn_contractNth]
    · exact contractNth_mem hA ha i j

omit [Group G] in
/-- The entries of a word followed by algebra inputs are homogeneous. -/
private theorem append_mem {p n : ℕ} {g : Fin p → G} {a : Fin p → A} {h : Fin n → G} {b : Fin n → A}
    (ha : ∀ i, a i ∈ Ag (g i)) (hb : ∀ i, b i ∈ Ag (h i)) (i : Fin (p + n)) :
    Fin.append a b i ∈ Ag (Fin.append g h i) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simpa only [Fin.append_left] using ha i
  · simpa only [Fin.append_right] using hb i

/-- Appending the coefficient `1` to a word does not change the product of its degrees. -/
private theorem prod_ofFn_snoc_one {n : ℕ} (g : Fin n → G) :
    (List.ofFn (Fin.snoc (α := fun _ ↦ G) g 1)).prod = (List.ofFn g).prod := by
  rw [List.ofFn_succ', List.prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]

section Comparison

variable [CharP R 2] (hd : IsUngradedDGAlgebra d) {l : Subgroup.center G}

/-- **The bar resolution of a graded `A∞` module is a graded `A∞` module** over the same `G`-set,
with differentials of the same degree. -/
theorem IsGraded.barResolution (hMm : Mm.IsGraded Ag Mg l)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) :
    (Mm.barResolution hd).IsGraded Ag (gradedPart Ag Mg l) l :=
  (IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff _).2
    ⟨op_smul_mem_gradedPart hA, hMm.barDifferential_mem_gradedPart hA hdl⟩

/-- **The section of the bar resolution is homogeneous of degree `1`** when `1 ∈ A` has degree
`1`. -/
theorem isHomogeneous_barSection (h₁ : (1 : A) ∈ Ag 1) :
    (Mm.barSection hd).IsHomogeneous Ag Mg (gradedPart Ag Mg l) l 1 := by
  refine UngradedAInfinityRightModuleHom.isHomogeneous_iff.2 fun n g a s m ha hm ↦ ?_
  rw [barSection_map_apply]
  convert gen_mem_gradedPart (Ag := Ag) (Mg := Mg) (l := (l : G))
    (g := Fin.snoc (α := fun _ ↦ G) g 1) (fun i ↦ ?_) hm using 1
  · rw [prod_ofFn_snoc_one, inv_one, one_smul, Nat.cast_succ, add_sub_cancel_right, zpow_natCast]
  · refine Fin.lastCases (by simpa using h₁) (fun i ↦ ?_) i
    simpa only [Fin.snoc_castSucc] using ha i

/-- **The augmentation of the bar resolution is homogeneous of degree `1`** when `M` is graded. -/
theorem IsGraded.isHomogeneous_barAugmentation (hMm : Mm.IsGraded Ag Mg l) :
    (Mm.barAugmentation hd).IsHomogeneous Ag (gradedPart Ag Mg l) Mg l 1 := by
  refine UngradedAInfinityRightModuleHom.isHomogeneous_iff.2 fun n h b s x hb hx ↦ ?_
  refine (gradedPart_le_iff (W := (Mg ((List.ofFn h).prod⁻¹ • (l : G) ^ n • (1 : G)⁻¹ • s)).comap
    ((Mm.barAugmentation hd).map n b))).2 (fun p g a t m ha hm hs ↦ ?_) hx
  rw [Submodule.mem_comap, barAugmentation_map_gen]
  convert hMm.act_mem (append_mem ha hb) hm using 1
  rw [List.ofFn_fin_append, List.prod_append, ← hs, inv_one, one_smul, ← zpow_natCast,
    ← zpow_natCast, inv_smul_zpow_smul_inv_smul_zpow_smul,
    show (n : ℤ) + p = ((p + 1 + n : ℕ) : ℤ) - 1 by push_cast; ring]

/-- **The homotopy of the bar resolution is homogeneous**, between morphisms of degree `1`, when
`1 ∈ A` has degree `1`. -/
theorem isHomogeneous_barHomotopy (h₁ : (1 : A) ∈ Ag 1) :
    (Mm.barHomotopy hd).IsHomogeneous Ag (gradedPart Ag Mg l) (gradedPart Ag Mg l) l 1 := by
  refine UngradedAInfinityRightModuleHom.Homotopy.isHomogeneous_iff.2 fun n h b s x hb hx ↦ ?_
  refine (gradedPart_le_iff (W := (gradedPart Ag Mg l
    ((List.ofFn h).prod⁻¹ • (l : G) ^ (n + 1) • (1 : G)⁻¹ • s)).comap
      ((Mm.barHomotopy hd).map n b))).2 (fun p g a t m ha hm hs ↦ ?_) hx
  rw [Submodule.mem_comap, barHomotopy_map_gen]
  convert gen_mem_gradedPart (Ag := Ag) (Mg := Mg) (l := (l : G))
    (g := Fin.snoc (α := fun _ ↦ G) (Fin.append g h) 1) (fun i ↦ ?_) hm using 1
  · rw [← hs, inv_one, one_smul, ← zpow_natCast, ← zpow_natCast,
      inv_smul_zpow_smul_inv_smul_zpow_smul, prod_ofFn_snoc_one, List.ofFn_fin_append,
      List.prod_append,
      show ((n + 1 : ℕ) : ℤ) + p = ((p + 1 + n + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
  · refine Fin.lastCases (by simpa using h₁) (fun i ↦ ?_) i
    simpa only [Fin.snoc_castSucc] using append_mem ha hb i

end Comparison

/-! ### The normalized bar resolution of a graded module -/

section Normalized

variable {K : Type*} {ι : K → A}

/-- The part **of degree `s`** of the normalized bar resolution: the image of that of the bar
resolution. -/
noncomputable def normalizedBarGradedPart (Mm : UngradedAInfinityRightModule d M) (ι : K → A)
    (Ag : G → Submodule R A) (Mg : S → Submodule R M) (l : G) (s : S) :
    Submodule R (Mm.NormalizedBarCarrier ι) :=
  (gradedPart Ag Mg l s).map (Mm.normalizedBarMk ι)

/-- An element of the normalized bar resolution has degree `s` exactly when it is the image of an
element of degree `s` of the bar resolution. -/
theorem mem_normalizedBarGradedPart_iff {l : G} {s : S} {z : Mm.NormalizedBarCarrier ι} :
    z ∈ Mm.normalizedBarGradedPart ι Ag Mg l s ↔
      ∃ x ∈ gradedPart Ag Mg l s, Mm.normalizedBarMk ι x = z :=
  Iff.rfl

/-- The projection of the bar resolution onto the normalized one preserves degrees. -/
theorem normalizedBarMk_mem_normalizedBarGradedPart {l : G} {s : S} {x : UngradedBarCarrier R A M}
    (hx : x ∈ gradedPart Ag Mg l s) :
    Mm.normalizedBarMk ι x ∈ Mm.normalizedBarGradedPart ι Ag Mg l s :=
  mem_normalizedBarGradedPart_iff.2 ⟨x, hx, rfl⟩

variable (Mm ι) in
/-- When the graded parts of `A` and of `M` span them, those of the normalized bar resolution span
it. -/
theorem iSup_normalizedBarGradedPart (hA : ⨆ g, Ag g = ⊤) (hM : ⨆ s, Mg s = ⊤) (l : G) :
    ⨆ s, Mm.normalizedBarGradedPart ι Ag Mg l s = ⊤ := by
  simp only [normalizedBarGradedPart]
  rw [← Submodule.map_iSup, iSup_gradedPart hA hM, Submodule.map_top, LinearMap.range_eq_top]
  exact Mm.normalizedBarMk_surjective

/-- The right action of `A` on the normalized bar resolution is graded. -/
theorem op_smul_mem_normalizedBarGradedPart
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h)) {l : G} {s : S} {g : G}
    {z : Mm.NormalizedBarCarrier ι} {c : A} (hz : z ∈ Mm.normalizedBarGradedPart ι Ag Mg l s)
    (hc : c ∈ Ag g) : op c • z ∈ Mm.normalizedBarGradedPart ι Ag Mg l (g⁻¹ • s) := by
  obtain ⟨x, hx, rfl⟩ := mem_normalizedBarGradedPart_iff.1 hz
  rw [← normalizedBarMk_smul]
  exact normalizedBarMk_mem_normalizedBarGradedPart (op_smul_mem_gradedPart hA hx hc)

variable [CharP R 2] (hd : IsUngradedDGAlgebra d) {l : Subgroup.center G}

/-- **The differential of the normalized bar resolution has degree `l`** when `M` is graded and the
differential of `A` has central degree `l`. -/
theorem IsGraded.normalizedBarDifferential_mem_normalizedBarGradedPart (hMm : Mm.IsGraded Ag Mg l)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) {s : S} {z : Mm.NormalizedBarCarrier ι}
    (hz : z ∈ Mm.normalizedBarGradedPart ι Ag Mg l s) :
    Mm.normalizedBarDifferential ι hd z ∈ Mm.normalizedBarGradedPart ι Ag Mg l ((l : G)⁻¹ • s) := by
  obtain ⟨x, hx, rfl⟩ := mem_normalizedBarGradedPart_iff.1 hz
  rw [normalizedBarDifferential_mk]
  exact normalizedBarMk_mem_normalizedBarGradedPart (hMm.barDifferential_mem_gradedPart hA hdl hx)

/-- **The normalized bar resolution of a graded `A∞` module is a graded `A∞` module** over the same
`G`-set, with differentials of the same degree. -/
theorem IsGraded.normalizedBarResolution (hMm : Mm.IsGraded Ag Mg l)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) :
    (Mm.normalizedBarResolution ι hd).IsGraded Ag (Mm.normalizedBarGradedPart ι Ag Mg l) l :=
  (IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff _).2
    ⟨op_smul_mem_normalizedBarGradedPart hA,
      hMm.normalizedBarDifferential_mem_normalizedBarGradedPart hd hA hdl⟩

/-- **The section of the normalized bar resolution is homogeneous of degree `1`** when `1 ∈ A` has
degree `1`. -/
theorem isHomogeneous_normalizedBarSection (h₁ : (1 : A) ∈ Ag 1) :
    (Mm.normalizedBarSection ι hd).IsHomogeneous Ag Mg (Mm.normalizedBarGradedPart ι Ag Mg l)
      l 1 := by
  refine UngradedAInfinityRightModuleHom.isHomogeneous_iff.2 fun n g a s m ha hm ↦ ?_
  rw [normalizedBarSection_map_apply, ← barSection_map_apply Mm hd]
  exact normalizedBarMk_mem_normalizedBarGradedPart
    ((isHomogeneous_barSection hd h₁).map_mem ha hm)

/-- **The augmentation of the normalized bar resolution is homogeneous of degree `1`** when `M` is
graded. -/
theorem IsGraded.isHomogeneous_normalizedBarAugmentation (hMm : Mm.IsGraded Ag Mg l)
    (hu : Mm.IsStrictlyUnital ι) :
    (normalizedBarAugmentation hd hu).IsHomogeneous Ag (Mm.normalizedBarGradedPart ι Ag Mg l) Mg
      l 1 := by
  refine UngradedAInfinityRightModuleHom.isHomogeneous_iff.2 fun n g a s z ha hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_normalizedBarGradedPart_iff.1 hz
  rw [normalizedBarAugmentation_map_mk]
  exact (hMm.isHomogeneous_barAugmentation hd).map_mem ha hx

/-- **The homotopy of the normalized bar resolution is homogeneous**, between morphisms of degree
`1`, when `1 ∈ A` has degree `1`. -/
theorem isHomogeneous_normalizedBarHomotopy (h₁ : (1 : A) ∈ Ag 1) (hu : Mm.IsStrictlyUnital ι) :
    (normalizedBarHomotopy hd hu).IsHomogeneous Ag (Mm.normalizedBarGradedPart ι Ag Mg l)
      (Mm.normalizedBarGradedPart ι Ag Mg l) l 1 := by
  refine UngradedAInfinityRightModuleHom.Homotopy.isHomogeneous_iff.2 fun n g a s z ha hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_normalizedBarGradedPart_iff.1 hz
  rw [normalizedBarHomotopy_map_mk]
  exact normalizedBarMk_mem_normalizedBarGradedPart
    ((isHomogeneous_barHomotopy hd h₁).map_mem ha hx)

end Normalized

end UngradedAInfinityRightModule

end TauCeti
