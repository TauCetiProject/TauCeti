/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ShiftedHarderNarasimhan
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Map
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The instability of a vector bundle of rank two on a curve

Let `X` be a normal curve over a field `k` and `E` a vector bundle of rank two on `X`. A line
subbundle `M` of `E`, that is, a saturated subsheaf of rank one, is the same as a line in the
generic fiber of `E`. The *instability* of `E` is the maximum of `deg M - deg (E / M)` over all line
subbundles `M`. It is unchanged by twisting `E` by a line bundle, so it is an invariant of the
associated `PGL₂`-bundle, and it is positive exactly when `E` is not semistable. In that case the
line subbundle computing it is unique.

A modification `E ⟶ F` of vector bundles of rank two with `deg F = deg E + 1` changes the
instability by exactly one.

## Main declarations

* `FixedRank.instabilityAlong k E L`: the integer `deg M - deg (E / M)` for the line subbundle `M`
  with generic fiber `L`.
* `FixedRank.instability k E`: the instability of `E`.
* `FixedRank.existsUnique_instabilityAlong_eq`: if the instability is positive, then exactly one
  line subbundle computes it.
* `FixedRank.instability_nonpos_iff`: `E` is semistable if and only if its instability is not
  positive.
* `FixedRank.instability_twist`: twisting by a line bundle does not change the instability.
* `FixedRank.instability_eq_add_one_or_sub_one`: a modification of degree one changes the
  instability by one.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.4.
-/

public section

open CategoryTheory Module MonoidalCategory
open scoped AlgebraicGeometry LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [IsNormalScheme X]

/-- The difference `deg M - deg (E / M) = 2 deg M - deg E` for the saturated line subbundle `M` of a
vector bundle `E` of rank two on a normal curve whose generic fiber is the line `L`. -/
def instabilityAlong (E : FixedRank X 2) (L : ℙ X.functionField ((genericFiber X).obj E.obj).obj) :
    ℤ :=
  have := Scheme.IsCurveOver.isNoetherian k X
  2 * degree k (E.obj.saturatedSubbundle L.submodule
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le) - vectorBundleDegree k E

/-- The defining formula of `instabilityAlong`. -/
theorem instabilityAlong_def [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1)
    (E : FixedRank X 2) (L : ℙ X.functionField ((genericFiber X).obj E.obj).obj) :
    instabilityAlong k E L =
      2 * degree k (E.obj.saturatedSubbundle L.submodule hX) - vectorBundleDegree k E :=
  (rfl)

/-- `instabilityAlong k E L` is the degree of the line subbundle `M` with generic fiber `L` minus
the degree of the quotient `E / M`. -/
theorem instabilityAlong_eq_degree_sub_degree [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) (E : FixedRank X 2)
    (L : ℙ X.functionField ((genericFiber X).obj E.obj).obj) :
    instabilityAlong k E L = degree k (E.obj.saturatedSubbundle L.submodule hX) -
      degree k (E.obj.quotientSaturatedSubbundle L.submodule hX) := by
  rw [instabilityAlong_def k hX, degree_quotientSaturatedSubbundle, degree_obj]
  ring

/-- The *instability* of a vector bundle `E` of rank two on a normal curve: the maximum of
`deg M - deg (E / M)` over the line subbundles `M` of `E`. -/
def instability (E : FixedRank X 2) : ℤ :=
  ⨆ L : ℙ X.functionField ((genericFiber X).obj E.obj).obj, instabilityAlong k E L

variable {k} {E F : FixedRank X 2}

variable (k) in
/-- **Two line subbundles cannot both destabilize**: for distinct line subbundles `M` and `M'` of a
vector bundle `E` of rank two, `M` embeds in `E / M'`, so `deg M + deg M' ≤ deg E`. -/
theorem instabilityAlong_add_instabilityAlong_nonpos
    {L L' : ℙ X.functionField ((genericFiber X).obj E.obj).obj} (h : L ≠ L') :
    instabilityAlong k E L + instabilityAlong k E L' ≤ 0 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have h2 : finrank X.functionField ((genericFiber X).obj E.obj).obj = 2 := by
    rw [finrank_genericFiber, rank_apply]
  have hd := degree_saturatedSubbundle_add_le k hX E.obj L.submodule L'.submodule
  have hdis : Disjoint L.submodule L'.submodule :=
    (Submodule.isAtom_iff_finrank_eq_one.mpr L.finrank_submodule).disjoint_of_ne
      (Submodule.isAtom_iff_finrank_eq_one.mpr L'.finrank_submodule)
      (Projectivization.submodule_injective.ne h)
  have hsup : L.submodule ⊔ L'.submodule = ⊤ :=
    Submodule.eq_top_of_disjoint _ _
      (by rw [h2, L.finrank_submodule, L'.finrank_submodule]) hdis
  rw [hdis.eq_bot, hsup, degree_saturatedSubbundle_bot, degree_saturatedSubbundle_top,
    degree_obj] at hd
  rw [instabilityAlong_def k hX, instabilityAlong_def k hX]
  linarith

variable (k) in
private theorem bddAbove_range_instabilityAlong (E : FixedRank X 2) :
    BddAbove (Set.range (instabilityAlong k E)) := by
  obtain ⟨L⟩ : Nonempty (ℙ X.functionField ((genericFiber X).obj E.obj).obj) := inferInstance
  refine ⟨max (instabilityAlong k E L) (-instabilityAlong k E L), ?_⟩
  rintro _ ⟨L', rfl⟩
  by_cases h : L' = L
  · exact h ▸ le_max_left _ _
  · exact le_max_of_le_right (le_neg_iff_add_nonpos_right.mpr
      (instabilityAlong_add_instabilityAlong_nonpos k h))

variable (k) in
/-- Every line subbundle bounds the instability from below. -/
theorem instabilityAlong_le_instability
    (L : ℙ X.functionField ((genericFiber X).obj E.obj).obj) :
    instabilityAlong k E L ≤ instability k E :=
  le_ciSup (bddAbove_range_instabilityAlong k E) L

variable (k E) in
/-- The maximum defining the instability is attained. -/
theorem exists_instabilityAlong_eq : ∃ L, instabilityAlong k E L = instability k E :=
  Int.csSup_mem (Set.range_nonempty _) (bddAbove_range_instabilityAlong k E)

/-- The instability is at most `n` exactly when no line subbundle exceeds `n`. -/
theorem instability_le_iff {n : ℤ} : instability k E ≤ n ↔ ∀ L, instabilityAlong k E L ≤ n :=
  ciSup_le_iff (bddAbove_range_instabilityAlong k E)

/-- A line subbundle `M` with `deg M ≥ deg (E / M)` computes the instability. -/
theorem instability_eq_of_nonneg {L : ℙ X.functionField ((genericFiber X).obj E.obj).obj}
    (hL : 0 ≤ instabilityAlong k E L) : instability k E = instabilityAlong k E L := by
  refine le_antisymm (instability_le_iff.mpr fun L' ↦ ?_) (instabilityAlong_le_instability k L)
  by_cases h : L' = L
  · rw [h]
  · linarith [instabilityAlong_add_instabilityAlong_nonpos k h]

/-- **The maximal line subbundle is unique**: a vector bundle of rank two with positive instability
has exactly one line subbundle computing its instability. -/
theorem existsUnique_instabilityAlong_eq (hE : 0 < instability k E) :
    ∃! L, instabilityAlong k E L = instability k E := by
  obtain ⟨L, hL⟩ := exists_instabilityAlong_eq k E
  refine ⟨L, hL, fun L' hL' ↦ by_contra fun h ↦ ?_⟩
  linarith [instabilityAlong_add_instabilityAlong_nonpos k h]

variable (k E) in
/-- The instability of a vector bundle of rank two has the parity of its degree. -/
theorem even_instability_add_vectorBundleDegree :
    Even (instability k E + vectorBundleDegree k E) := by
  obtain ⟨L, hL⟩ := exists_instabilityAlong_eq k E
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  rw [← hL, instabilityAlong_def k hX, sub_add_cancel]
  exact even_two_mul _

/-- **Instability measures the failure of semistability**: a vector bundle of rank two is semistable
exactly when its instability is not positive. -/
theorem instability_nonpos_iff [IsLocallyNoetherian X] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    instability k E ≤ 0 ↔ IsShiftedSemistable k (0 : ℕ → 𝕜) E.obj := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have h2 : finrank X.functionField ((genericFiber X).obj E.obj).obj = 2 := by
    rw [finrank_genericFiber, rank_apply]
  simp only [instability_le_iff, isShiftedSemistable_iff k hX, shiftedSlope_zero,
    rank_saturatedSubbundle, rank_apply, degree_obj, instabilityAlong_def k hX]
  -- For a line, the slope inequality is the inequality of the instability.
  have key (n : ℤ) : (n : 𝕜) / (1 : ℕ) ≤ (vectorBundleDegree k E : 𝕜) / (2 : ℕ) ↔
      2 * n - vectorBundleDegree k E ≤ 0 := by
    rw [Nat.cast_one, div_one, le_div_iff₀ (by simp), sub_nonpos, ← Int.cast_le (R := 𝕜)]
    simp [mul_comm]
  refine ⟨fun h W hW ↦ ?_, fun h L ↦ ?_⟩
  · have hpos : 0 < finrank X.functionField W :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hW)
    have hle : finrank X.functionField W ≤ 2 :=
      (Submodule.finrank_le W).trans_eq h2
    obtain h1 | h1 : finrank X.functionField W = 1 ∨ finrank X.functionField W = 2 := by omega
    · have := h (.mk'' W h1)
      rw [Projectivization.submodule_mk''] at this
      rw [h1]
      exact (key _).mpr this
    · obtain rfl := Submodule.eq_top_of_finrank_eq (h1.trans h2.symm)
      rw [h1, degree_saturatedSubbundle_top, degree_obj]
  · have := h L.submodule (Submodule.ne_bot_iff _ |>.mpr ⟨L.rep, by
      rw [L.submodule_eq]; exact Submodule.mem_span_singleton_self _, L.rep_ne_zero⟩)
    rw [L.finrank_submodule] at this
    exact (key _).mp this

/-- A line bundle `M` that maps to `E` by a monomorphism of sheaves bounds the instability of `E`
from below, whether or not its image is saturated. -/
theorem two_mul_vectorBundleDegree_sub_le_instability {M : FixedRank X 1} (f : M.obj ⟶ E.obj)
    [Mono f.hom] : 2 * vectorBundleDegree k M - vectorBundleDegree k E ≤ instability k E := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have hf : finrank X.functionField ((⊤ : Submodule X.functionField
      ((genericFiber X).obj M.obj).obj).map ((genericFiber X).map f).hom.hom) = 1 := by
    rw [← (Submodule.equivMapOfInjective _ (genericFiber_map_injective f) ⊤).finrank_eq,
      finrank_top, finrank_genericFiber, rank_apply]
  have h := degree_saturatedSubbundle_le_degree_saturatedSubbundle_map hX f (W := ⊤) k
  have hL := instabilityAlong_le_instability k (E := E) (.mk'' _ hf)
  rw [instabilityAlong_def k hX, Projectivization.submodule_mk''] at hL
  rw [degree_saturatedSubbundle_top, degree_obj] at h
  linarith

variable (k E) in
/-- The instability of `E` is computed by a line subbundle `M ⟶ E`. -/
theorem exists_mono_two_mul_vectorBundleDegree_sub_eq_instability :
    ∃ (M : FixedRank X 1) (f : M.obj ⟶ E.obj), Mono f.hom ∧
      2 * vectorBundleDegree k M - vectorBundleDegree k E = instability k E := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  obtain ⟨L, hL⟩ := exists_instabilityAlong_eq k E
  rw [← hL, instabilityAlong_def k hX]
  let M : FixedRank X 1 := ⟨E.obj.saturatedSubbundle L.submodule hX,
    (isConstantRank_iff _ _).mpr fun x ↦ by rw [rank_saturatedSubbundle, L.finrank_submodule]⟩
  exact ⟨M, E.obj.saturatedSubbundleι L.submodule hX, inferInstance, by rw [← degree_obj]⟩

/-- Vector bundles of rank two with isomorphic underlying modules have the same instability. -/
theorem instability_congr (e : E.obj.obj ≅ F.obj.obj) : instability k E = instability k F := by
  suffices key : ∀ {E F : FixedRank X 2}, (E.obj.obj ≅ F.obj.obj) →
      instability k E ≤ instability k F from (key e).antisymm (key e.symm)
  intro E F e
  obtain ⟨M, f, _, hf⟩ := exists_mono_two_mul_vectorBundleDegree_sub_eq_instability k E
  let g : M.obj ⟶ F.obj := ObjectProperty.homMk (f.hom ≫ e.hom)
  have : Mono g.hom := by
    rw [ObjectProperty.homMk_hom]
    infer_instance
  rw [← hf, vectorBundleDegree_congr k e]
  exact two_mul_vectorBundleDegree_sub_le_instability g

/-- **Twisting by a line bundle does not change the instability**, which is therefore an invariant
of the associated `PGL₂`-bundle. -/
@[simp]
theorem instability_twist (E : FixedRank X 2) (N : InvertibleSheaf X) :
    instability k (E.twist N) = instability k E := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have key (E : FixedRank X 2) (N : InvertibleSheaf X) :
      instability k E ≤ instability k (E.twist N) := by
    obtain ⟨M, f, _, hf⟩ := exists_mono_two_mul_vectorBundleDegree_sub_eq_instability k E
    let g : (M.twist N).obj ⟶ (E.twist N).obj := ObjectProperty.homMk <|
      eqToHom (twist_obj_obj M N) ≫ f.hom ▷ N.obj ≫ eqToHom (twist_obj_obj E N).symm
    have : Mono g.hom := by
      have : Mono (f.hom ▷ N.obj) := (tensorRight N.obj).map_mono f.hom
      rw [ObjectProperty.homMk_hom]
      infer_instance
    have h := two_mul_vectorBundleDegree_sub_le_instability (k := k) g
    rw [vectorBundleDegree_twist k hX, vectorBundleDegree_twist k hX] at h
    push_cast at h
    linarith
  refine le_antisymm ((key _ N.dual).trans (instability_congr ?_).le) (key E N)
  exact ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso ((isConstantRank X 2).ι.mapIso
    (twistTensorProductIso E N N.dual ≪≫
      twistCongr (Iso.refl E) (InvertibleSheaf.tensorDualIso N) ≪≫ twistTrivialIso E)))

/-! ### Instability along a modification -/

/-- **Instability along a modification.** Let `f : E ⟶ F` be a monomorphism of vector bundles of
rank two. The value of `deg M - deg (E / M)` for the line subbundle `M` of `E` with generic fiber
`L`, and the corresponding value for `F`, differ by at most `deg F - deg E`. -/
theorem abs_instabilityAlong_map_sub_le (f : E.obj ⟶ F.obj) [Mono f.hom]
    (L : ℙ X.functionField ((genericFiber X).obj E.obj).obj) :
    |instabilityAlong k F (L.map ((genericFiber X).map f).hom.hom (genericFiber_map_injective f)) -
      instabilityAlong k E L| ≤ vectorBundleDegree k F - vectorBundleDegree k E := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have h₁ := degree_saturatedSubbundle_le_degree_saturatedSubbundle_map hX f (W := L.submodule) k
  have h₂ := degree_saturatedSubbundle_map_add_degree_le hX f (W := L.submodule) k
    (by rw [rank_apply, rank_apply])
  rw [degree_obj, degree_obj] at h₂
  rw [instabilityAlong_def k hX, instabilityAlong_def k hX, Projectivization.submodule_map, abs_le]
  constructor <;> linarith

/-- If `deg F = deg E + 1` for a modification `f : E ⟶ F` of vector bundles of rank two, then the
values of `deg M - deg (E / M)` for a line subbundle of `E` and for the corresponding line subbundle
of `F` differ by exactly one. -/
theorem instabilityAlong_map_eq_add_one_or_sub_one (f : E.obj ⟶ F.obj) [Mono f.hom]
    (hd : vectorBundleDegree k F = vectorBundleDegree k E + 1)
    (L : ℙ X.functionField ((genericFiber X).obj E.obj).obj) :
    instabilityAlong k F (L.map ((genericFiber X).map f).hom.hom (genericFiber_map_injective f)) =
        instabilityAlong k E L + 1 ∨
      instabilityAlong k F (L.map ((genericFiber X).map f).hom.hom (genericFiber_map_injective f)) =
        instabilityAlong k E L - 1 := by
  have h := abs_le.mp (abs_instabilityAlong_map_sub_le (k := k) f L)
  have := Scheme.IsCurveOver.isNoetherian k X
  have h₁ := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  rw [instabilityAlong_def k h₁, instabilityAlong_def k h₁] at h ⊢
  omega

/-- **An elementary modification changes the instability by exactly one**: if `f : E ⟶ F` is a
monomorphism of vector bundles of rank two and `deg F = deg E + 1`, then the instabilities of `E`
and `F` differ by one. -/
theorem instability_eq_add_one_or_sub_one (f : E.obj ⟶ F.obj) [Mono f.hom]
    (hd : vectorBundleDegree k F = vectorBundleDegree k E + 1) :
    instability k F = instability k E + 1 ∨ instability k F = instability k E - 1 := by
  have h (L) := abs_le.mp (abs_instabilityAlong_map_sub_le (k := k) f L)
  have h₁ : instability k F ≤ instability k E + 1 := instability_le_iff.mpr fun L' ↦ by
    obtain ⟨L, rfl⟩ := (Projectivization.map_bijective
      (genericFiber_map_bijective f (by rw [rank_apply, rank_apply]))).surjective L'
    linarith [h L, instabilityAlong_le_instability k L]
  have h₂ : instability k E ≤ instability k F + 1 := instability_le_iff.mpr fun L ↦ by
    linarith [h L, instabilityAlong_le_instability k
      (L.map ((genericFiber X).map f).hom.hom (genericFiber_map_injective f))]
  -- The two instabilities have opposite parity, so they are not equal.
  obtain ⟨a, ha⟩ := even_instability_add_vectorBundleDegree k E
  obtain ⟨b, hb⟩ := even_instability_add_vectorBundleDegree k F
  omega

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
