/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Abelianization
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteSubextension
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Functoriality of the local Weil group under finite extensions

Let `L/K` be a finite extension of nonarchimedean local fields, embedded in a separable closure of
`K` by `ι`, with residue degree `f = f(L/K)`. The embedding identifies `G_L` with the open subgroup
of `G_K` fixing `ι(L)` (`TauCeti.absoluteGaloisGroupExtend`). An element of `G_L` acting on
`L^{ur}` as the `n`-th power of the arithmetic Frobenius of `L` acts on `K^{ur}` as the `f n`-th
power of that of `K`, and conversely an element of `G_L` acting on `K^{ur}` as an integral power of
Frobenius has that power divisible by `f`. So the local Weil group of `L` is exactly the part of the
local Weil group of `K` lying in `G_L`, and the embedding restricts to the **Weil transfer**

`TauCeti.ClassFieldTheory.weilTransfer K L ι : W_L →* W_K`,

an open embedding with image of index `[L : K]`, along which the degree is multiplied by
the residue degree: `deg_K (weilTransfer w) = f · deg_L w`. The degrees agree only when `L/K` is
totally ramified.

When `L/K` is normal, restriction of automorphisms along `ι` gives the **Weil restriction**

`TauCeti.ClassFieldTheory.weilRestrict K L ι : W_K →* Gal(L/K)`,

which is surjective because `W_K` is dense in `G_K`, and whose kernel is the image of the Weil
transfer: `1 → W_L → W_K → Gal(L/K) → 1` is exact.

## Main definitions

* `TauCeti.ClassFieldTheory.weilTransfer K L ι`: the Weil transfer `W_L →* W_K`.
* `TauCeti.ClassFieldTheory.weilRestrict K L ι`: for `L/K` normal, the restriction
  `W_K →* Gal(L/K)`.

## Main results

* `TauCeti.ClassFieldTheory.absoluteGaloisGroupExtend_mem_localWeilGroup_iff`: `W_L` is the
  preimage of `W_K` in `G_L`.
* `TauCeti.ClassFieldTheory.weilDegree_weilTransfer`,
  `TauCeti.ClassFieldTheory.toAdd_weilDegree_weilTransfer`: `deg_K ∘ weilTransfer = f · deg_L`.
* `TauCeti.ClassFieldTheory.range_weilDegree_comp_weilTransfer`,
  `TauCeti.ClassFieldTheory.ker_weilDegree_comp_weilTransfer`: the image and the kernel of
  `deg_K ∘ weilTransfer`.
* `TauCeti.ClassFieldTheory.injective_weilTransfer`,
  `TauCeti.ClassFieldTheory.continuous_weilTransfer`: the Weil transfer is a continuous injection.
* `TauCeti.ClassFieldTheory.range_weilTransfer`,
  `TauCeti.ClassFieldTheory.isOpen_range_weilTransfer`,
  `TauCeti.ClassFieldTheory.index_range_weilTransfer`: its image is the part of `W_K` lying in
  `G_L`, an open subgroup of index `[L : K]`.
* `TauCeti.ClassFieldTheory.isOpenEmbedding_weilTransfer`: the Weil transfer is an open
  embedding for the Weil topologies.
* `TauCeti.ClassFieldTheory.exists_forall_weilTransfer_eq_weilTransfer_weilTransfer`: in a tower
  `K ⊆ L ⊆ M`, the Weil transfer `W_M → W_K` is that through `W_L` up to an automorphism of `W_M`
  that is trivial on `W_M^ab`.
* `TauCeti.ClassFieldTheory.surjective_weilRestrict`,
  `TauCeti.ClassFieldTheory.range_weilTransfer_eq_ker_weilRestrict`: for `L/K` normal, the
  restriction `W_K → Gal(L/K)` is surjective with kernel the image of the Weil transfer.
* `TauCeti.ClassFieldTheory.restrictNormalHom_weilRestrict`: the Weil restrictions of a tower are
  compatible with restriction of automorphisms.
* `TauCeti.ClassFieldTheory.continuous_weilRestrict`: the Weil restriction is continuous.
* `TauCeti.ClassFieldTheory.weilRestrict_smul_residueField_eq_pow`: for `L/K` normal, the
  elements of degree one act on the residue field of `L` by `x ↦ x ^ q`.
* `TauCeti.ClassFieldTheory.weilRestrict_eq_frobeniusAlgEquiv_zpow`: for `L/K` unramified, `w`
  restricts to the power of the arithmetic Frobenius with exponent the degree of `w`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
-/

public section

noncomputable section

open ValuativeRel Topology

namespace TauCeti.ClassFieldTheory

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section Transfer

variable (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] (ι : L →ₐ[K] SeparableClosure K)

variable {K L} [FiniteDimensional K L] in
/-- **The Weil group of `L` inside that of `K`.** An element of `G_L` lies in the local Weil group
of `L` exactly when its image in `G_K` lies in the local Weil group of `K`. -/
@[simp]
theorem absoluteGaloisGroupExtend_mem_localWeilGroup_iff {τ : Field.absoluteGaloisGroup L} :
    absoluteGaloisGroupExtend K L ι τ ∈ localWeilGroup K ↔ τ ∈ localWeilGroup L := by
  rw [mem_localWeilGroup_iff, mem_localWeilGroup_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨_,
    (restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow_iff ι τ n).2 hn⟩⟩
  obtain ⟨n, rfl⟩ :=
    inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow ι hm
  exact ⟨n, (restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow_iff ι τ n).1 hm⟩

/-! ### The Weil transfer -/

/-- **The Weil transfer** `W_L →* W_K` along a compatible extension `L/K` embedded by `ι`: the
restriction of the embedding `G_L →* G_K` of absolute Galois groups to the Weil groups.

This is the inclusion of `W_L` in `W_K`. It is not the transfer map (Verlagerung) of group theory,
which goes in the other direction, from the abelianization of `W_K` to that of `W_L`. -/
def weilTransfer : WeilGroup L →* WeilGroup K :=
  haveI : FiniteDimensional K L := finite_of_valuativeExtension K L
  (weilGroupEquivLocalWeilGroup K).symm.toMonoidHom.comp
    (((absoluteGaloisGroupExtend K L ι).comp (weilToAbsolute L)).codRestrict (localWeilGroup K)
      fun w ↦ (absoluteGaloisGroupExtend_mem_localWeilGroup_iff ι).2
        (weilToAbsolute_mem_localWeilGroup w))

variable {K L}

variable [FiniteDimensional K L] in
/-- **The characterization of the Weil transfer**: in `G_K`, the Weil transfer of `w ∈ W_L` is the
image of `w ∈ G_L` under the embedding of absolute Galois groups. -/
@[simp]
theorem weilToAbsolute_weilTransfer (w : WeilGroup L) :
    weilToAbsolute K (weilTransfer K L ι w) =
      absoluteGaloisGroupExtend K L ι (weilToAbsolute L w) :=
  weilToAbsolute_weilGroupEquivLocalWeilGroup_symm K _

/-- **The degree along the Weil transfer** is multiplied by the residue degree:
`deg_K (weilTransfer w) = f(L/K) · deg_L w`. -/
@[simp]
theorem weilDegree_weilTransfer (w : WeilGroup L) :
    weilDegree K (weilTransfer K L ι w) = weilDegree L w ^ inertiaDegree K L := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  rw [weilDegree_eq_iff, weilToAbsolute_weilTransfer, toAdd_pow, nsmul_eq_mul]
  exact (restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow_iff ι _ _).2
    (restrictMaximalUnramifiedHom_weilToAbsolute w)

/-- The degree along the Weil transfer in additive form:
`deg_K (weilTransfer w) = f(L/K) · deg_L w`. -/
theorem toAdd_weilDegree_weilTransfer (w : WeilGroup L) :
    (weilDegree K (weilTransfer K L ι w)).toAdd = inertiaDegree K L * (weilDegree L w).toAdd := by
  rw [weilDegree_weilTransfer, toAdd_pow, nsmul_eq_mul]

/-- The degrees in `W_K` of the elements of `W_L` are the `f`-th powers of the degrees of the
elements of `W_K`, for `f` the residue degree of `L/K`. -/
theorem range_weilDegree_comp_weilTransfer :
    ((weilDegree K).comp (weilTransfer K L ι)).range =
      (weilDegree K ^ inertiaDegree K L).range := by
  ext n
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply, weilDegree_weilTransfer, pow_apply]
  rw [← (surjective_weilDegree L).exists (p := fun m ↦ m ^ inertiaDegree K L = n),
    ← (surjective_weilDegree K).exists (p := fun m ↦ m ^ inertiaDegree K L = n)]

/-- An element of `W_L` has degree `0` in `W_K` exactly when it has degree `0` in `W_L`. -/
theorem ker_weilDegree_comp_weilTransfer :
    ((weilDegree K).comp (weilTransfer K L ι)).ker = (weilDegree L).ker := by
  ext w
  simp [(inertiaDegree_pos (K := K) (L := L)).ne']

variable [FiniteDimensional K L] in
/-- An element of inertia of `L` maps to inertia of `K` under the Weil transfer. -/
@[simp]
theorem weilTransfer_inertiaToWeil (σ : inertiaSubgroup L) :
    weilTransfer K L ι (inertiaToWeil L σ) =
      inertiaToWeil K ⟨absoluteGaloisGroupExtend K L ι σ,
        (absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 σ.property⟩ :=
  injective_weilToAbsolute K (by simp)

variable (K L)

/-- **The Weil transfer is injective.** -/
theorem injective_weilTransfer : Function.Injective (weilTransfer K L ι) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  exact fun _ _ h ↦ injective_weilToAbsolute L <| injective_absoluteGaloisGroupExtend K L ι <| by
    simpa using congrArg (weilToAbsolute K) h

/-- **The Weil transfer is continuous** for the Weil topologies. -/
@[fun_prop]
theorem continuous_weilTransfer : Continuous (weilTransfer K L ι) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  refine (isEmbedding_weilToAbsolute_prod_weilDegree K).continuous_iff.2 ?_
  have h : (weilToAbsolute K).prod (weilDegree K) ∘ weilTransfer K L ι =
      fun w ↦ (absoluteGaloisGroupExtend K L ι (weilToAbsolute L w),
        weilDegree L w ^ inertiaDegree K L) :=
    funext fun w ↦ Prod.ext (weilToAbsolute_weilTransfer ι w) (weilDegree_weilTransfer ι w)
  rw [h]
  exact ((continuous_absoluteGaloisGroupExtend K L ι).comp (continuous_weilToAbsolute L)).prodMk
    ((continuous_weilDegree L).pow _)

/-- **The Weil transfer is a topological embedding** for the Weil topologies: under
`w ↦ (w, deg w)` it becomes the product of the embedding `G_L → G_K`, a continuous injection of
compact Hausdorff groups, with multiplication by the residue degree on the discrete `ℤ`. -/
theorem isEmbedding_weilTransfer : IsEmbedding (weilTransfer K L ι) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  have hext : IsEmbedding (absoluteGaloisGroupExtend K L ι) :=
    ((continuous_absoluteGaloisGroupExtend K L ι).isClosedEmbedding
      (injective_absoluteGaloisGroupExtend K L ι)).isEmbedding
  have hinj : Function.Injective fun n : Multiplicative ℤ ↦ n ^ inertiaDegree K L :=
    pow_left_injective (inertiaDegree_pos (K := K) (L := L)).ne'
  have hpow : IsEmbedding fun n : Multiplicative ℤ ↦ n ^ inertiaDegree K L :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology hinj
      fun _ _ ↦ isOpen_discrete _).isEmbedding
  refine .of_comp (continuous_weilTransfer K L ι)
    (isEmbedding_weilToAbsolute_prod_weilDegree K).continuous ?_
  have h : (weilToAbsolute K).prod (weilDegree K) ∘ weilTransfer K L ι =
      Prod.map (absoluteGaloisGroupExtend K L ι) (fun n ↦ n ^ inertiaDegree K L) ∘
        (weilToAbsolute L).prod (weilDegree L) :=
    funext fun w ↦ Prod.ext (weilToAbsolute_weilTransfer ι w) (weilDegree_weilTransfer ι w)
  rw [h]
  exact (hext.prodMap hpow).comp (isEmbedding_weilToAbsolute_prod_weilDegree L)

variable [FiniteDimensional K L] in
/-- **The image of the Weil transfer** consists of the elements of `W_K` lying in `G_L`. -/
theorem range_weilTransfer :
    (weilTransfer K L ι).range =
      (absoluteGaloisGroupExtend K L ι).range.comap (weilToAbsolute K) := by
  ext w
  refine ⟨?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · rintro ⟨w', rfl⟩
    exact ⟨weilToAbsolute L w', (weilToAbsolute_weilTransfer ι w').symm⟩
  · -- `τ` lies in the Weil group of `L`, since its image `w` lies in that of `K`.
    have hτL : τ ∈ localWeilGroup L := (absoluteGaloisGroupExtend_mem_localWeilGroup_iff ι).1
      (hτ ▸ weilToAbsolute_mem_localWeilGroup w)
    refine ⟨(weilGroupEquivLocalWeilGroup L).symm ⟨τ, hτL⟩, injective_weilToAbsolute K ?_⟩
    rw [weilToAbsolute_weilTransfer, weilToAbsolute_weilGroupEquivLocalWeilGroup_symm, hτ]

/-- **The image of the Weil transfer is open** in `W_K`. -/
theorem isOpen_range_weilTransfer :
    IsOpen ((weilTransfer K L ι).range : Set (WeilGroup K)) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  rw [range_weilTransfer]
  exact (isOpen_range_absoluteGaloisGroupExtend K L ι).preimage (continuous_weilToAbsolute K)

/-- **The Weil transfer is an open embedding**: an embedding with open image. -/
theorem isOpenEmbedding_weilTransfer : IsOpenEmbedding (weilTransfer K L ι) :=
  ⟨isEmbedding_weilTransfer K L ι, isOpen_range_weilTransfer K L ι⟩

/-- **The Weil transfer is an open map.** -/
theorem isOpenMap_weilTransfer : IsOpenMap (weilTransfer K L ι) :=
  (isOpenEmbedding_weilTransfer K L ι).isOpenMap

/-- **The image of the Weil transfer has index `[L : K]`** in `W_K`, as the image of `G_L` has in
`G_K`, since `W_K` is dense in `G_K`. -/
theorem index_range_weilTransfer :
    (weilTransfer K L ι).range.index = Module.finrank K L := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  rw [range_weilTransfer,
    Subgroup.index_comap_of_denseRange (denseRange_weilToAbsolute K)
      (isOpen_range_absoluteGaloisGroupExtend K L ι),
    index_range_absoluteGaloisGroupExtend]

/-- The image of the Weil transfer has finite index `[L : K]` in `W_K`. -/
instance finiteIndex_range_weilTransfer : (weilTransfer K L ι).range.FiniteIndex :=
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  ⟨by rw [index_range_weilTransfer]; exact Module.finrank_pos.ne'⟩

variable {K L} in
/-- **The inclusions of Weil groups in a tower.** Let `K ⊆ L ⊆ M` with `M` embedded in `Kˢ` by `κ`.
For a suitable embedding `j` of `M` in `Lˢ`, the composite `W_M → W_L → W_K` is the inclusion
`W_M → W_K` up to an automorphism `e` of `W_M` that is trivial on `W_M^ab`. -/
theorem exists_forall_weilTransfer_eq_weilTransfer_weilTransfer {M : Type*} [Field M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [ValuativeExtension K M] [ValuativeExtension L M]
    (κ : M →ₐ[K] SeparableClosure K) :
    ∃ (j : M →ₐ[L] SeparableClosure L) (e : WeilGroup M ≃* WeilGroup M),
      (∀ s, (e s : TopologicalAbelianization (WeilGroup M)) = s) ∧
      ∀ s, weilTransfer K M κ (e s) =
        weilTransfer K L (κ.comp (IsScalarTower.toAlgHom K L M)) (weilTransfer L M j s) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  have : FiniteDimensional K M := finite_of_valuativeExtension K M
  have : FiniteDimensional L M := finite_of_valuativeExtension L M
  set σ := κ.comp (IsScalarTower.toAlgHom K L M)
  have hκ (x : L) : κ (algebraMap L M x) = σ x := by
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  -- the embedding of `M` in `Lˢ` that corresponds to `κ`
  let j : M →ₐ[L] SeparableClosure L := σ.liftToSeparableClosure κ hκ
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_absoluteGaloisGroupExtend_absoluteGaloisGroupExtend_eq_conj
    K L σ M j κ (σ.separableClosureRingEquiv_liftToSeparableClosure κ hκ)
  -- The two inclusions of `W_M` differ by the conjugation by `g`, under which `W_M` is stable.
  let f := weilGroupEquivLocalWeilGroup M
  let e : WeilGroup M ≃* WeilGroup M := (f.trans (MulAut.conjNormal g)).trans f.symm
  have he (s : WeilGroup M) : weilToAbsolute M (e s) = g * weilToAbsolute M s * g⁻¹ := by
    simp [e, f, MulAut.conjNormal_apply]
  refine ⟨j, e, fun s ↦ injective_weilToAbsoluteAbelianization M ?_,
    fun s ↦ injective_weilToAbsolute K ?_⟩
  · rw [weilToAbsoluteAbelianization_mk, weilToAbsoluteAbelianization_mk, he, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]
  · simp only [weilToAbsolute_weilTransfer, hg, he, map_mul, map_inv]

end Transfer

/-! ### The Weil restriction -/

section Restrict

variable (L : Type v) [Field L] [Algebra K L] (ι : L →ₐ[K] SeparableClosure K) [Normal K L]

/-- **The Weil restriction** `W_K →* Gal(L/K)` for a normal extension `L/K` embedded by `ι`: an
element of the Weil group of `K` acts on the image of `ι`, and so on `L`. -/
def weilRestrict : WeilGroup K →* Gal(L/K) :=
  ι.restrictNormalHom.comp
    ((absoluteGaloisGroupRestrictEquiv K).toMulEquiv.toMonoidHom.comp (weilToAbsolute K))

variable {K L} in
/-- The Weil restriction of `w` is the restriction along `ι` of the automorphism `w` of `Kˢ`. -/
theorem weilRestrict_apply (w : WeilGroup K) :
    weilRestrict K L ι w =
      ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K (weilToAbsolute K w)) :=
  (rfl)

variable {K L} in
/-- **The characterization of the Weil restriction**: `weilRestrict K L ι w` is the automorphism of
`L` through which `w` acts on `ι(L)`. -/
@[simp]
theorem weilRestrict_commutes (w : WeilGroup K) (x : L) :
    ι (weilRestrict K L ι w x) = absoluteGaloisGroupRestrictEquiv K (weilToAbsolute K w) (ι x) := by
  rw [weilRestrict_apply, AlgHom.restrictNormalHom_commutes]

variable {K L} in
/-- In a tower `K ⊆ L ⊆ M` the restriction `W_K → Gal(L/K)` is the restriction `W_K → Gal(M/K)`
followed by `Gal(M/K) → Gal(L/K)`. -/
@[simp]
theorem restrictNormalHom_weilRestrict {M : Type*} [Field M] [Algebra K M] [Normal K M]
    [Algebra L M] [IsScalarTower K L M] (κ : M →ₐ[K] SeparableClosure K) (w : WeilGroup K) :
    AlgEquiv.restrictNormalHom L (weilRestrict K M κ w) =
      weilRestrict K L (κ.comp (IsScalarTower.toAlgHom K L M)) w := by
  rw [weilRestrict_apply, weilRestrict_apply, ← AlgHom.restrictNormalHom_toAlgHom,
    AlgHom.restrictNormalHom_restrictNormalHom]

/-- The Weil restriction is continuous. -/
@[fun_prop]
theorem continuous_weilRestrict : Continuous (weilRestrict K L ι) :=
  (ι.isQuotientMap_restrictNormalHom.continuous.comp
    ((absoluteGaloisGroupRestrictEquiv K).continuous.comp (continuous_weilToAbsolute K))).congr
      fun w ↦ (weilRestrict_apply ι w).symm

variable [FiniteDimensional K L] in
/-- **The Weil restriction is surjective**, since `W_K` is dense in `G_K` and the fibres of
restriction `G_K → Gal(L/K)` are cosets of the open subgroup `galoisSubgroup K L ι`. -/
theorem surjective_weilRestrict : Function.Surjective (weilRestrict K L ι) := fun g ↦ by
  obtain ⟨σ, rfl⟩ := ι.restrictNormalHom_surjective g
  -- The coset `σ • galoisSubgroup K L ι` is open, so it meets the dense image of `W_K` in `Kˢ`.
  have hdense : DenseRange fun w : WeilGroup K ↦ absoluteGaloisGroupRestrictEquiv K
      (weilToAbsolute K w) :=
    (absoluteGaloisGroupRestrictEquiv K).surjective.denseRange.comp (denseRange_weilToAbsolute K)
      (absoluteGaloisGroupRestrictEquiv K).continuous
  obtain ⟨w, hw⟩ := hdense.exists_mem_open ((galoisSubgroup K L ι).isOpen.leftCoset σ)
    ⟨σ, mem_own_leftCoset (galoisSubgroup K L ι).toSubgroup.toSubmonoid σ⟩
  have hmem : ι.restrictNormalHom (σ⁻¹ * absoluteGaloisGroupRestrictEquiv K (weilToAbsolute K w)) =
      1 := by
    rw [← MonoidHom.mem_ker, AlgHom.ker_restrictNormalHom, ← galoisSubgroup_toSubgroup,
      OpenSubgroup.mem_toSubgroup]
    exact (mem_leftCoset_iff σ).1 hw
  refine ⟨w, ?_⟩
  rw [weilRestrict_apply, ← mul_inv_cancel_left σ (absoluteGaloisGroupRestrictEquiv K _), map_mul,
    hmem, mul_one]

/-- **Exactness of `1 → W_L → W_K → Gal(L/K) → 1` in the middle**: the image of the Weil
transfer is the kernel of the Weil restriction. -/
theorem range_weilTransfer_eq_ker_weilRestrict [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] :
    (weilTransfer K L ι).range = (weilRestrict K L ι).ker := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  ext w
  rw [iff_comm, range_weilTransfer, Subgroup.mem_comap, mem_range_absoluteGaloisGroupExtend_iff,
    ← OpenSubgroup.mem_toSubgroup, galoisSubgroup_toSubgroup, ← AlgHom.ker_restrictNormalHom,
    MonoidHom.mem_ker, MonoidHom.mem_ker, weilRestrict_apply]

end Restrict

section ResidueField

variable {K} {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- **Elements of degree one act on the residue field as Frobenius.** For `L/K` normal, possibly
ramified, the restriction to `L` of an element of degree `1` of `W_K` acts on the residue field of
`L` by `x ↦ x ^ q`, where `q` is the cardinality of the residue field of `K`. -/
theorem weilRestrict_smul_residueField_eq_pow [Normal K L] {φ : WeilGroup K}
    (hφ : weilDegree K φ = Multiplicative.ofAdd 1) (x : 𝓀[L]) :
    weilRestrict K L ι φ • x = x ^ Nat.card 𝓀[K] := by
  refine (weilDegree_eq_ofAdd_one_iff.1 hφ).smul_residueField_eq_pow
    ((IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)).comp ι) (fun y ↦ ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, weilRestrict_commutes]
  -- `rw` does not reach this goal: `weilToAbsolute K φ` lies in `Field.absoluteGaloisGroup K`,
  -- which is `Gal(AlgebraicClosure K/K)` by definition only.
  exact coe_absoluteGaloisGroupRestrictEquiv_apply K _ _

variable [IsGalois K L] [IsUnramified K L]

/-- For `L/K` unramified, the elements of degree `1` of `W_K` restrict to the arithmetic Frobenius
of `L/K`. -/
private theorem weilRestrict_eq_frobeniusAlgEquiv {φ : WeilGroup K}
    (hφ : weilDegree K φ = Multiplicative.ofAdd 1) :
    weilRestrict K L ι φ = frobeniusAlgEquiv (K := K) (L := L) := by
  refine (residueFieldAutEquiv (K := K) (L := L)).injective (AlgEquiv.ext fun x ↦ ?_)
  simp only [residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
    MulSemiringAction.toAlgEquiv_apply, frobeniusAlgEquiv_smul_residueField,
    weilRestrict_smul_residueField_eq_pow ι hφ]

/-- **The Weil restriction of an unramified extension is given by the degree**: for `L/K`
unramified, `w ∈ W_K` restricts to the power of the arithmetic Frobenius of `L/K` whose exponent is
the degree of `w`. -/
theorem weilRestrict_eq_frobeniusAlgEquiv_zpow (w : WeilGroup K) :
    weilRestrict K L ι w = frobeniusAlgEquiv (K := K) (L := L) ^ (weilDegree K w).toAdd := by
  obtain ⟨φ, hφ⟩ := surjective_weilDegree K (Multiplicative.ofAdd 1)
  -- `w * φ ^ (1 - deg w)` has degree `1`
  have h := weilRestrict_eq_frobeniusAlgEquiv ι (φ := w * φ ^ (1 - (weilDegree K w).toAdd)) <| by
    rw [map_mul, map_zpow, hφ, ← ofAdd_zsmul, ← ofAdd_toAdd (weilDegree K w), ← ofAdd_add]
    simp
  rw [map_mul, map_zpow, weilRestrict_eq_frobeniusAlgEquiv ι hφ] at h
  rw [eq_mul_inv_of_mul_eq h, ← zpow_neg, mul_self_zpow]
  simp

end ResidueField

end TauCeti.ClassFieldTheory
