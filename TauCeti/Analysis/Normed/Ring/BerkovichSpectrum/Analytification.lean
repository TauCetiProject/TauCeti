/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.GaussNorm
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Localization
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The Berkovich analytification of an affine scheme over a seminormed ring

Let `k` be a seminormed commutative ring, for instance `ℤ` with its usual absolute value or a
field with the trivial absolute value, and let `A` be a commutative `k`-algebra. The Berkovich
analytification `(Spec A / k)^an` of `Spec A` over `k` (`TauCeti.AffineAnalytification k A`) is
the set of multiplicative seminorms `x` on `A` whose restriction to `k` is dominated by the norm,
`x (algebraMap k A c) ≤ ‖c‖`, with the topology of pointwise convergence. No bound is imposed on
the elements of `A` themselves, so for `A = k[T]` the coordinate `T` takes arbitrarily large
values: this is the union over all radii of the Berkovich spectra of the closed polydiscs, not a
single affinoid spectrum. Over `ℤ` with its usual absolute value the restriction condition is
automatic, and over a trivially valued field it says that `x` is trivial on the nonzero
constants.

These spaces are the affine charts of the analytification `U^an` of a scheme `U` of finite type
over `k`. This file develops them as such:

* `TauCeti.AffineAnalytification.toSpectrum`: the structure map `(Spec A / k)^an → M(k)` to the
  Berkovich spectrum of `k`, restriction to `k`. For `A = k` it is a homeomorphism
  (`TauCeti.AffineAnalytification.spectrumHomeomorph`), so the analytification of `Spec k` is
  `M(k)`; over a normed field it is a single point.
* `TauCeti.AffineAnalytification.comap`: a `k`-algebra homomorphism `A →ₐ[k] B`, that is a
  morphism `Spec B → Spec A` of `k`-schemes, induces the continuous map
  `(Spec B / k)^an → (Spec A / k)^an` composing a seminorm with it, contravariantly functorially
  and over `M(k)`.
* `TauCeti.AffineAnalytification.toPrimeSpectrum`: the continuous kernel map
  `(Spec A / k)^an → Spec A`, sending a point to the prime ideal on which it vanishes, compatible
  with `TauCeti.AffineAnalytification.comap` and `PrimeSpectrum.comap`.
* `TauCeti.AffineAnalytification.localizationHomeomorph`: for a localization `B` of `A` at a
  submonoid `M`, `TauCeti.AffineAnalytification.comap` is a homeomorphism from `(Spec B / k)^an`
  onto the points that do not vanish on `M`. For `B = A_f` this is an open embedding onto the
  preimage of the principal open set `D(f)`
  (`TauCeti.AffineAnalytification.isOpenEmbedding_comap_of_isLocalization_away`), along which the
  affine charts of a scheme glue.
* `TauCeti.AffineAnalytification.instT2Space`: the analytification is Hausdorff.
* `TauCeti.AffineAnalytification.isCompact_setOf_forall_apply_le`: if `s` generates `A` as a
  `k`-algebra, the points bounded by `r` on `s` form a compact set. Hence for `A` of finite type
  over `k` the analytification is locally compact and σ-compact
  (`TauCeti.AffineAnalytification.instWeaklyLocallyCompactSpace`,
  `TauCeti.AffineAnalytification.instSigmaCompactSpace`).
* `TauCeti.AffineAnalytification.gaussPoint`: the Gauss point `∑ aᵢ Tⁱ ↦ maxᵢ x aᵢ * r ^ i` of
  radius `r` of the analytic affine line over a nonarchimedean point `x` of `M(k)`. Its kernel
  (`TauCeti.AffineAnalytification.mem_toPrimeSpectrum_gaussPoint_asIdeal`) is zero when `x` has
  trivial kernel, so it lies over the generic point of the affine line: the analytification has
  more points than the closed points of `Spec A`.

The completed residue field `ℋ(x)` of a point is that of its underlying seminorm,
`MulRingSeminorm.ResidueField`.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.5.
* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1.
-/

public section

open Set Topology

namespace TauCeti

/-- The Berkovich analytification `(Spec A / k)^an` of the affine scheme `Spec A` over a
seminormed commutative ring `k`: the multiplicative seminorms on the `k`-algebra `A` whose
restriction to `k` is dominated by the norm of `k`. Its topology, the topology of pointwise
convergence, is `TauCeti.AffineAnalytification.instTopologicalSpace`. -/
structure AffineAnalytification (k A : Type*) [SeminormedCommRing k] [CommRing A]
    [Algebra k A] where
  /-- The underlying multiplicative seminorm of a point of the analytification. -/
  toMulRingSeminorm : MulRingSeminorm A
  /-- On `k`, a point of the analytification is dominated by the norm. -/
  apply_algebraMap_le' : ∀ c : k, toMulRingSeminorm (algebraMap k A c) ≤ ‖c‖

namespace AffineAnalytification

section Basic

variable {k A B C : Type*} [SeminormedCommRing k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C]

instance : FunLike (AffineAnalytification k A) A ℝ where
  coe x := x.toMulRingSeminorm
  coe_injective x y h := by
    obtain ⟨p, _⟩ := x
    obtain ⟨q, _⟩ := y
    congr
    exact DFunLike.coe_injective h

instance : MulRingSeminormClass (AffineAnalytification k A) A ℝ where
  map_zero x := map_zero x.toMulRingSeminorm
  map_one x := map_one x.toMulRingSeminorm
  map_mul x := map_mul x.toMulRingSeminorm
  map_add_le_add x := map_add_le_add x.toMulRingSeminorm
  map_neg_eq_map x := map_neg_eq_map x.toMulRingSeminorm

@[simp]
theorem coe_toMulRingSeminorm (x : AffineAnalytification k A) : ⇑x.toMulRingSeminorm = ⇑x :=
  (rfl)

@[simp]
theorem coe_mk (p : MulRingSeminorm A) (hp : ∀ c : k, p (algebraMap k A c) ≤ ‖c‖) :
    ⇑(⟨p, hp⟩ : AffineAnalytification k A) = ⇑p :=
  (rfl)

/-- Two points of the analytification with the same values are equal. -/
@[ext]
theorem ext {x y : AffineAnalytification k A} (h : ∀ a, x a = y a) : x = y :=
  DFunLike.ext x y h

theorem toMulRingSeminorm_injective :
    Function.Injective (toMulRingSeminorm : AffineAnalytification k A → MulRingSeminorm A) :=
  fun x y h => ext fun a => by simp [← coe_toMulRingSeminorm, h]

/-- On `k`, a point of the analytification is dominated by the norm. -/
theorem apply_algebraMap_le (x : AffineAnalytification k A) (c : k) :
    x (algebraMap k A c) ≤ ‖c‖ :=
  x.apply_algebraMap_le' c

/-! ### The topology of pointwise convergence -/

/-- The topology of pointwise convergence on the analytification, induced by the evaluation map
`(Spec A / k)^an → (A → ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace (AffineAnalytification k A) :=
  .induced (fun x : AffineAnalytification k A => (x : A → ℝ)) inferInstance

/-- Evaluation embeds the analytification into the product space `A → ℝ`. -/
theorem isEmbedding_coe : IsEmbedding (fun x : AffineAnalytification k A => (x : A → ℝ)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

/-- A map into the analytification is continuous exactly when each of its evaluations is. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → AffineAnalytification k A} :
    Continuous f ↔ ∀ a, Continuous fun z => f z a := by
  rw [isEmbedding_coe.isInducing.continuous_iff, continuous_pi_iff]
  rfl

/-- The evaluation map of the analytification is continuous. -/
@[fun_prop, continuity]
theorem continuous_coe : Continuous (fun x : AffineAnalytification k A => (x : A → ℝ)) :=
  isEmbedding_coe.continuous

/-- Evaluation at an element of `A` is continuous on the analytification. -/
@[fun_prop, continuity]
theorem continuous_eval (a : A) : Continuous fun x : AffineAnalytification k A => x a :=
  (_root_.continuous_apply a).comp continuous_coe

/-- The image of the evaluation map: the functions underlying multiplicative seminorms
(`MulRingSeminorm.range_coe`) with `v (algebraMap k A c) ≤ ‖c‖` for every `c : k`. -/
theorem range_coe : range (fun x : AffineAnalytification k A => (x : A → ℝ)) =
    range (fun p : MulRingSeminorm A => (p : A → ℝ)) ∩
      {v | ∀ c : k, v (algebraMap k A c) ≤ ‖c‖} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.toMulRingSeminorm, rfl⟩, x.apply_algebraMap_le⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- The image of the evaluation map of the analytification is closed in `A → ℝ`. -/
theorem isClosed_range_coe :
    IsClosed (range (fun x : AffineAnalytification k A => (x : A → ℝ))) := by
  rw [range_coe, ofPred_forall]
  exact MulRingSeminorm.isClosed_range_coe.inter <|
    isClosed_iInter fun c => isClosed_le (by fun_prop) (by fun_prop)

/-- The evaluation map of the analytification is a closed embedding. -/
theorem isClosedEmbedding_coe :
    IsClosedEmbedding (fun x : AffineAnalytification k A => (x : A → ℝ)) :=
  ⟨isEmbedding_coe, isClosed_range_coe⟩

/-- The analytification is Hausdorff. -/
instance instT2Space : T2Space (AffineAnalytification k A) :=
  isEmbedding_coe.t2Space

/-! ### The structure map to the Berkovich spectrum of the base -/

/-- The structure map `(Spec A / k)^an → M(k)`, restricting a point to `k`. -/
noncomputable def toSpectrum : C(AffineAnalytification k A, Spectrum k) where
  toFun x := ⟨x.toMulRingSeminorm.comp (algebraMap k A), fun c => by
    simpa using x.apply_algebraMap_le c⟩
  continuous_toFun := Spectrum.continuous_iff.mpr fun c => by
    simpa using continuous_eval (k := k) (algebraMap k A c)

@[simp]
theorem toSpectrum_apply (x : AffineAnalytification k A) (c : k) :
    toSpectrum x c = x (algebraMap k A c) := by
  simp [toSpectrum]

/-! ### Functoriality -/

/-- The continuous map `(Spec B / k)^an → (Spec A / k)^an`, `x ↦ x ∘ f`, induced by a
`k`-algebra homomorphism `f : A →ₐ[k] B`, that is by the morphism `Spec B → Spec A`. -/
noncomputable def comap (f : A →ₐ[k] B) :
    C(AffineAnalytification k B, AffineAnalytification k A) where
  toFun x := ⟨x.toMulRingSeminorm.comp f.toRingHom, fun c => by
    simpa using x.apply_algebraMap_le c⟩
  continuous_toFun := continuous_iff.mpr fun a => by simpa using continuous_eval (k := k) (f a)

@[simp]
theorem comap_apply (f : A →ₐ[k] B) (x : AffineAnalytification k B) (a : A) :
    comap f x a = x (f a) := by
  simp [comap]

@[simp]
theorem comap_id : comap (AlgHom.id k A) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => ext fun a => by simp

theorem comap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  ContinuousMap.ext fun x => ext fun a => by simp

/-- The map induced by a `k`-algebra homomorphism lies over `M(k)`. -/
@[simp]
theorem toSpectrum_comap (f : A →ₐ[k] B) (x : AffineAnalytification k B) :
    toSpectrum (comap f x) = toSpectrum x :=
  Spectrum.ext fun c => by simp

/-! ### The analytification of `Spec k` -/

/-- The structure map is a homeomorphism from the analytification of `Spec k` over `k` onto the
Berkovich spectrum `M(k)`. -/
noncomputable def spectrumHomeomorph : AffineAnalytification k k ≃ₜ Spectrum k where
  toFun := toSpectrum
  invFun y := ⟨y.toMulRingSeminorm, fun c => by simpa using y.apply_le_norm c⟩
  left_inv x := ext fun a => by simp
  right_inv y := Spectrum.ext fun c => by simp
  continuous_toFun := toSpectrum.continuous
  continuous_invFun := continuous_iff.mpr fun a => by simpa using Spectrum.continuous_eval a

@[simp]
theorem spectrumHomeomorph_apply (x : AffineAnalytification k k) :
    spectrumHomeomorph x = toSpectrum x :=
  (rfl)

@[simp]
theorem spectrumHomeomorph_symm_apply (y : Spectrum k) (c : k) :
    spectrumHomeomorph.symm y c = y c :=
  (rfl)

/-! ### The kernel map to the prime spectrum -/

/-- The kernel map `(Spec A / k)^an → Spec A`, sending a point to the prime ideal of the elements
on which it vanishes. -/
noncomputable def toPrimeSpectrum : C(AffineAnalytification k A, PrimeSpectrum A) where
  toFun x := ⟨x.toMulRingSeminorm.ker, inferInstance⟩
  continuous_toFun := PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    convert (isOpen_compl_singleton (x := (0 : ℝ))).preimage (continuous_eval (k := k) a) using 1
    ext x
    simp

@[simp]
theorem mem_toPrimeSpectrum_asIdeal (x : AffineAnalytification k A) (a : A) :
    a ∈ (toPrimeSpectrum x).asIdeal ↔ x a = 0 :=
  x.toMulRingSeminorm.mem_ker

/-- The points lying over the principal open set `D(f)` of `Spec A` are those not vanishing at
`f`. -/
theorem preimage_toPrimeSpectrum_basicOpen (f : A) :
    toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) =
      {x : AffineAnalytification k A | x f ≠ 0} := by
  ext x
  simp

/-- The kernel map commutes with the maps induced by a `k`-algebra homomorphism. -/
@[simp]
theorem toPrimeSpectrum_comap (f : A →ₐ[k] B) (x : AffineAnalytification k B) :
    toPrimeSpectrum (comap f x) = PrimeSpectrum.comap f.toRingHom (toPrimeSpectrum x) :=
  PrimeSpectrum.ext <| Ideal.ext fun a => by simp

/-! ### Compactness -/

/-- If the points `x` with `x b ≤ r` for every `b ∈ s` are considered, every element of the
subalgebra generated by `s` is bounded on them by a constant. -/
theorem exists_forall_apply_le_of_mem_adjoin {s : Set A} (r : ℝ) {a : A}
    (ha : a ∈ Algebra.adjoin k s) :
    ∃ C, ∀ x : AffineAnalytification k A, (∀ b ∈ s, x b ≤ r) → x a ≤ C := by
  induction ha using Algebra.adjoin_induction with
  | mem b hb => exact ⟨r, fun x hx => hx b hb⟩
  | algebraMap c => exact ⟨‖c‖, fun x _ => x.apply_algebraMap_le c⟩
  | add a b _ _ ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨D, hD⟩ := hb
    exact ⟨C + D, fun x hx => (map_add_le_add x a b).trans (add_le_add (hC x hx) (hD x hx))⟩
  | mul a b _ _ ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨D, hD⟩ := hb
    refine ⟨max C 0 * D, fun x hx => ?_⟩
    rw [map_mul]
    exact mul_le_mul ((hC x hx).trans (le_max_left _ _)) (hD x hx) (apply_nonneg x b)
      (le_max_right _ _)

/-- If `s` generates `A` as a `k`-algebra, the points of the analytification bounded by `r` on
`s` form a compact set. -/
theorem isCompact_setOf_forall_apply_le {s : Set A} (hs : Algebra.adjoin k s = ⊤) (r : ℝ) :
    IsCompact {x : AffineAnalytification k A | ∀ a ∈ s, x a ≤ r} := by
  choose C hC using fun a => exists_forall_apply_le_of_mem_adjoin (k := k) r
    (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin k s)
  have hpre : {x : AffineAnalytification k A | ∀ a ∈ s, x a ≤ r} =
      (fun x : AffineAnalytification k A => (x : A → ℝ)) ⁻¹' {v | ∀ a ∈ s, v a ≤ r} :=
    rfl
  have hclosed : IsClosed {v : A → ℝ | ∀ a ∈ s, v a ≤ r} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const
  rw [isEmbedding_coe.isCompact_iff, hpre, image_preimage_eq_range_inter]
  refine (isCompact_univ_pi fun a => isCompact_Icc (a := 0) (b := C a)).of_isClosed_subset
    (isClosed_range_coe.inter hclosed) ?_
  rintro _ ⟨⟨x, rfl⟩, hx⟩ a -
  exact ⟨apply_nonneg x a, hC a x hx⟩

/-- The analytification of a finitely generated `k`-algebra is locally compact: a point has the
compact neighbourhood of the points bounded on a finite set of generators by a constant larger
than its own values there. -/
instance instWeaklyLocallyCompactSpace [Algebra.FiniteType k A] :
    WeaklyLocallyCompactSpace (AffineAnalytification k A) where
  exists_compact_mem_nhds x := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
    obtain ⟨r, hr⟩ := ((s.finite_toSet.image x).bddAbove)
    refine ⟨_, isCompact_setOf_forall_apply_le hs (r + 1), Filter.mem_of_superset
      ((isOpen_biInter_finset fun a _ => isOpen_lt (continuous_eval a) continuous_const).mem_nhds
        (mem_iInter₂.mpr fun a ha => (hr (mem_image_of_mem x ha)).trans_lt (lt_add_one r)))
      fun y hy a ha => (mem_iInter₂.mp hy a ha).le⟩

/-- The analytification of a finitely generated `k`-algebra is σ-compact: it is the union of the
compact sets of points bounded by `n` on a finite set of generators. -/
instance instSigmaCompactSpace [Algebra.FiniteType k A] :
    SigmaCompactSpace (AffineAnalytification k A) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  refine ⟨⟨fun n : ℕ => {x | ∀ a ∈ (s : Set A), x a ≤ n},
    fun n => isCompact_setOf_forall_apply_le hs n, eq_univ_of_forall fun x => ?_⟩⟩
  obtain ⟨r, hr⟩ := ((s.finite_toSet.image x).bddAbove)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact mem_iUnion.mpr ⟨n, fun a ha => (hr (mem_image_of_mem x ha)).trans hn⟩

/-! ### Localizations and principal open subsets -/

section Localization

variable (M : Submonoid A) (S : Type*) [CommRing S] [Algebra k S] [Algebra A S]
  [IsScalarTower k A S] [IsLocalization M S]

/-- For a localization `S` of `A` at a submonoid `M`, restriction along `A → S` is a
homeomorphism from the analytification of `Spec S` onto the subspace of points of the
analytification of `Spec A` that do not vanish on `M`. Its inverse extends a point `x` by
`a / m ↦ x a / x m` (`MulRingSeminorm.localization`). -/
noncomputable def localizationHomeomorph :
    AffineAnalytification k S ≃ₜ {x : AffineAnalytification k A // ∀ m ∈ M, x m ≠ 0} where
  toFun y := ⟨comap (IsScalarTower.toAlgHom k A S) y, fun m hm => by
    simpa using y.toMulRingSeminorm.apply_algebraMap_ne_zero_of_isLocalization hm⟩
  invFun x := ⟨x.val.toMulRingSeminorm.localization S x.property, fun c => by
    rw [IsScalarTower.algebraMap_apply k A S, MulRingSeminorm.localization_algebraMap]
    exact x.val.apply_algebraMap_le c⟩
  left_inv y := toMulRingSeminorm_injective <|
    (MulRingSeminorm.eq_localization _ S _ fun a => by simp).symm
  right_inv x := Subtype.ext <| ext fun a => by simp
  continuous_toFun := (comap _).continuous.subtype_mk _
  continuous_invFun := continuous_iff.mpr fun b => by
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M b
    simp only [coe_mk, MulRingSeminorm.localization_mk', coe_toMulRingSeminorm]
    exact ((continuous_eval a).comp continuous_subtypeVal).div
      ((continuous_eval (m : A)).comp continuous_subtypeVal) fun x => x.property m m.property

@[simp]
theorem coe_localizationHomeomorph_apply (y : AffineAnalytification k S) :
    (localizationHomeomorph M S y : AffineAnalytification k A) =
      comap (IsScalarTower.toAlgHom k A S) y :=
  (rfl)

@[simp]
theorem localizationHomeomorph_symm_apply_mk'
    (x : {x : AffineAnalytification k A // ∀ m ∈ M, x m ≠ 0}) (a : A) (m : M) :
    (localizationHomeomorph M S).symm x (IsLocalization.mk' S a m) = x.val a / x.val m :=
  MulRingSeminorm.localization_mk' _ S _ a m

@[simp]
theorem localizationHomeomorph_symm_apply_algebraMap
    (x : {x : AffineAnalytification k A // ∀ m ∈ M, x m ≠ 0}) (a : A) :
    (localizationHomeomorph M S).symm x (algebraMap A S a) = x.val a :=
  MulRingSeminorm.localization_algebraMap _ S _ a

/-- The homeomorphism `localizationHomeomorph`, followed by the inclusion of the subspace, is the
map of analytifications induced by `A → S`. -/
theorem val_comp_localizationHomeomorph :
    Subtype.val ∘ localizationHomeomorph M S = comap (k := k) (IsScalarTower.toAlgHom k A S) :=
  funext (coe_localizationHomeomorph_apply M S)

include M in
/-- For a localization `S` of `A`, the map of analytifications induced by `A → S` is an
embedding. -/
theorem isEmbedding_comap_of_isLocalization :
    IsEmbedding (comap (k := k) (IsScalarTower.toAlgHom k A S)) := by
  rw [← val_comp_localizationHomeomorph M S]
  exact IsEmbedding.subtypeVal.comp (localizationHomeomorph M S).isEmbedding

include M in
/-- For a localization `S` of `A` at `M`, the image of the analytification of `Spec S` consists
of the points of the analytification of `Spec A` that do not vanish on `M`. -/
theorem range_comap_of_isLocalization :
    range (comap (k := k) (IsScalarTower.toAlgHom k A S)) = {x | ∀ m ∈ M, x m ≠ 0} := by
  rw [← val_comp_localizationHomeomorph M S, range_comp, (localizationHomeomorph M S).range_coe,
    image_univ, Subtype.range_coe_subtype]

/-- For the localization `S = A_f` of `A` at an element `f`, the image of the analytification
of `Spec A_f` consists of the points lying over the principal open set `D(f)`, those not
vanishing at `f`. -/
theorem range_comap_of_isLocalization_away (f : A) [IsLocalization.Away f S] :
    range (comap (k := k) (IsScalarTower.toAlgHom k A S)) =
      toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
  rw [range_comap_of_isLocalization (Submonoid.powers f) S, preimage_toPrimeSpectrum_basicOpen]
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun h => h f (Submonoid.mem_powers f), ?_⟩
  rintro h _ ⟨n, rfl⟩
  simpa using pow_ne_zero n h

/-- For the localization `S = A_f` of `A` at an element `f`, the map of analytifications induced by
`A → A_f` is an open embedding. -/
theorem isOpenEmbedding_comap_of_isLocalization_away (f : A) [IsLocalization.Away f S] :
    IsOpenEmbedding (comap (k := k) (IsScalarTower.toAlgHom k A S)) :=
  ⟨isEmbedding_comap_of_isLocalization (Submonoid.powers f) S, by
    rw [range_comap_of_isLocalization_away S f]
    exact (PrimeSpectrum.basicOpen f).isOpen.preimage toPrimeSpectrum.continuous⟩

end Localization

end Basic

section GaussPoint

open Polynomial

variable {k : Type*} [SeminormedCommRing k]

/-- The Gauss point of radius `r > 0` of the analytic affine line `(𝔸¹_k / k)^an` over a
nonarchimedean point `x` of `M(k)`: the point `∑ aᵢ Tⁱ ↦ maxᵢ x aᵢ * r ^ i` of the analytification
of `Spec k[T]` (`MulRingSeminorm.gaussNorm`). It lies over `x`, and its kernel consists of the
polynomials with all coefficients in the kernel of `x`; so when `x` has trivial kernel, the
Gauss point lies over the generic point of the affine line. -/
noncomputable def gaussPoint (x : Spectrum k) (hx : IsNonarchimedean x) (r : ℝ) (hr : 0 < r) :
    AffineAnalytification k k[X] :=
  ⟨x.toMulRingSeminorm.gaussNorm (by rwa [Spectrum.coe_toMulRingSeminorm]) r hr, fun c => by
    simpa [Polynomial.algebraMap_eq] using x.apply_le_norm c⟩

variable (x : Spectrum k) (hx : IsNonarchimedean x) {r : ℝ} (hr : 0 < r)

theorem gaussPoint_apply (f : k[X]) : gaussPoint x hx r hr f = f.gaussNorm x r :=
  MulRingSeminorm.gaussNorm_apply _ hr f

@[simp]
theorem gaussPoint_C (c : k) : gaussPoint x hx r hr (C c) = x c :=
  MulRingSeminorm.gaussNorm_C _ hr c

/-- The Gauss point of radius `r` gives the coordinate the value `r`. -/
@[simp]
theorem gaussPoint_X : gaussPoint x hx r hr X = r :=
  MulRingSeminorm.gaussNorm_X _ hr

/-- The Gauss point over `x` lies over `x`. -/
@[simp]
theorem toSpectrum_gaussPoint : toSpectrum (gaussPoint x hx r hr) = x :=
  Spectrum.ext fun c => by simp [Polynomial.algebraMap_eq]

/-- The kernel of the Gauss point over `x` consists of the polynomials whose coefficients all
lie in the kernel of `x`. -/
theorem mem_toPrimeSpectrum_gaussPoint_asIdeal (f : k[X]) :
    f ∈ (toPrimeSpectrum (gaussPoint x hx r hr)).asIdeal ↔ ∀ i, x (f.coeff i) = 0 :=
  (mem_toPrimeSpectrum_asIdeal _ f).trans (MulRingSeminorm.gaussNorm_eq_zero_iff _ hr)

end GaussPoint

section NormedField

variable {K : Type*} [NormedField K]

/-- Over a normed field `K`, the analytification of `Spec K` is a single point. -/
noncomputable instance : Unique (AffineAnalytification K K) :=
  spectrumHomeomorph.toEquiv.unique

end NormedField

end AffineAnalytification

end TauCeti
