/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Abelianization
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteSubextension
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# The image of the local Artin map and the Artin map into the Weil group

Let `K` be a nonarchimedean local field. The absolute local Artin map `artinMap K : Kˣ →* G_K^ab`
has dense image, but it is not surjective. This file identifies its image: it is the subgroup
`integralUnramifiedSubgroup K` of classes whose unramified coordinate in `ℤ̂` is an integer
(`range_artinMap`), which is also the image of the abelianized Weil group `W_K^ab → G_K^ab`
(`range_weilToAbsoluteAbelianization`). So a class in `G_K^ab` is an Artin symbol exactly when it
is the class of an element of the Weil group (`mem_range_artinMap_iff`).

Since `W_K^ab → G_K^ab` is injective, the Artin map therefore factors uniquely through `W_K^ab`,
as `weilArtinMap K : Kˣ →* W_K^ab`. Unlike `artinMap K`, it is surjective, and it is a quotient
map of topological groups: it is continuous, because the topology of `W_K^ab` is the one induced
by `x ↦ (x, deg x)` into `G_K^ab × ℤ` and the degree of `weilArtinMap K x` is the normalized
valuation of `x`, and it is open by the open mapping theorem, since `Kˣ` is σ-compact and `W_K^ab`
is locally compact. Its kernel is that of `artinMap K`.

The inclusion of the image in `integralUnramifiedSubgroup K` is the computation of the unramified
coordinate of an Artin symbol as the normalized valuation (`unramifiedCoordinate_artinMap`). For
the reverse inclusion, a class with unramified coordinate `n ∈ ℤ` differs from the Artin symbol of
an element of valuation `n` by a class with trivial coordinate, that is, by the image of an
element of inertia, and these are the Artin symbols of the units of `𝒪[K]`
(`map_artinMap_unitFiltration_zero`).

None of this needs local existence, so it holds for every nonarchimedean local field, in every
characteristic.

## Main results

* `TauCeti.ClassFieldTheory.range_artinMap`: the image of the absolute local Artin map is the
  subgroup of classes with integral unramified coordinate.
* `TauCeti.ClassFieldTheory.mem_range_artinMap_iff`: a class in `G_K^ab` is an Artin symbol exactly
  when it is the class of an element of the Weil group.
* `TauCeti.ClassFieldTheory.not_surjective_artinMap`: the absolute local Artin map is not
  surjective.
* `TauCeti.ClassFieldTheory.weilArtinMap`: the local Artin map `Kˣ →* W_K^ab`, characterized by
  `weilToAbsoluteAbelianization_weilArtinMap` and `weilDegreeAbelianization_weilArtinMap`.
* `TauCeti.ClassFieldTheory.continuous_weilArtinMap`,
  `TauCeti.ClassFieldTheory.isOpenMap_weilArtinMap`,
  `TauCeti.ClassFieldTheory.surjective_weilArtinMap` and
  `TauCeti.ClassFieldTheory.ker_weilArtinMap`: it is a continuous open surjection with the same
  kernel as `artinMap K`.
* `TauCeti.ClassFieldTheory.mk_weilTransfer_eq_weilArtinMap_normUnits`: along a finite extension
  `L/K`, the inclusion `W_L → W_K` corresponds to the norm `Lˣ → Kˣ`.
* `TauCeti.ClassFieldTheory.transfer_eq_weilArtinMap_unitsMap`: the transfer `W_K → W_L^ab`
  corresponds to the inclusion `Kˣ → Lˣ`.
* `TauCeti.ClassFieldTheory.mk_eq_weilArtinMap_smul`: for `L/K` normal, conjugation by `w ∈ W_K` on
  `W_L^ab` corresponds to the action of the image of `w` in `Gal(L/K)` on `Lˣ`.
* `TauCeti.ClassFieldTheory.exists_forall_weilTransfer_eq_weilTransfer_weilTransfer`: in a tower
  `K ⊆ L ⊆ M`, the inclusion `W_M → W_K` is that through `W_L` up to an inner automorphism of `G_M`.
* `TauCeti.ClassFieldTheory.exists_weilTransfer_eq_and_mk_eq_weilArtinMap_normUnits`: in a tower
  `K ⊆ L ⊆ M`, the inclusion `W_M → W_L`, both groups inside `W_K`, corresponds to `N_{M/L}`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VI, §2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The image of the absolute local Artin map** consists exactly of the classes in `G_K^ab`
whose unramified coordinate is an integer. -/
theorem range_artinMap : (artinMap K).range = integralUnramifiedSubgroup K := by
  ext y
  rw [mem_integralUnramifiedSubgroup_iff]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨normalizedValuation K x, (unramifiedCoordinate_artinMap K x).symm⟩
  · -- `y` differs from the Artin symbol of an element `x` of valuation `n` by a class with
    -- trivial unramified coordinate, which is the Artin symbol of a unit.
    obtain ⟨x, hx⟩ := normalizedValuation_surjective (K := K) n
    have hy : y * (artinMap K x)⁻¹ ∈ (unramifiedCoordinate K).toMonoidHom.ker := by
      have hn' : unramifiedCoordinate K y = zHat.ofInt n := hn.symm
      simp [MonoidHom.mem_ker, hx, hn']
    rw [ker_unramifiedCoordinate, ← map_artinMap_unitFiltration_zero] at hy
    obtain ⟨u, -, hu⟩ := hy
    exact ⟨u * x, by rw [map_mul, hu, inv_mul_cancel_right]⟩

/-- **The Artin symbols are the classes of the Weil group.** A class in `G_K^ab` is the Artin
symbol of an element of `Kˣ` exactly when it is the class of an element of the local Weil group
`W_K`. -/
theorem mem_range_artinMap_iff (y : Field.absoluteGaloisGroupAbelianization K) :
    y ∈ (artinMap K).range ↔
      ∃ w : WeilGroup K,
        (QuotientGroup.mk (weilToAbsolute K w) :
          Field.absoluteGaloisGroupAbelianization K) = y := by
  rw [range_artinMap, ← range_weilToAbsoluteAbelianization]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨w, (weilToAbsoluteAbelianization_mk K w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, weilToAbsoluteAbelianization_mk K w⟩

/-- **The absolute local Artin map is not surjective**: the unramified coordinate of an Artin
symbol is an integer, while the unramified coordinate takes every value in `ℤ̂ ≠ ℤ`. -/
theorem not_surjective_artinMap : ¬ Function.Surjective (artinMap K) := fun h ↦
  zHat.not_surjective_ofInt fun z ↦ by
    obtain ⟨y, rfl⟩ := unramifiedCoordinate_surjective K z
    exact (mem_integralUnramifiedSubgroup_iff K y).1 <|
      range_artinMap K ▸ (artinMap K).mem_range.2 (h y)

/-! ### The Artin map into the abelianized Weil group -/

/-- **The local Artin map into the abelianized Weil group**, `Kˣ →* W_K^ab`: the lift of the
absolute local Artin map `artinMap K` along the injection `W_K^ab → G_K^ab`
(`weilToAbsoluteAbelianization_weilArtinMap`), which exists because both maps have the same image
(`range_artinMap`, `range_weilToAbsoluteAbelianization`). It is surjective
(`surjective_weilArtinMap`), and it is an isomorphism of topological groups
(`localWeilArtinEquiv`). -/
def weilArtinMap : Kˣ →* TopologicalAbelianization (WeilGroup K) :=
  (weilAbelianizationEquivIntegralUnramified K).symm.toMonoidHom.comp <|
    (artinMap K).codRestrict _ fun x ↦ range_artinMap K ▸ ⟨x, rfl⟩

/-- The image of `weilArtinMap K x` in `G_K^ab` is the Artin symbol of `x`. Since
`W_K^ab → G_K^ab` is injective, this determines `weilArtinMap K`. -/
@[simp]
theorem weilToAbsoluteAbelianization_weilArtinMap (x : Kˣ) :
    weilToAbsoluteAbelianization K (weilArtinMap K x) = artinMap K x :=
  weilToAbsoluteAbelianization_weilAbelianizationEquivIntegralUnramified_symm K _

/-- The degree of `weilArtinMap K x` is the normalized valuation of `x`. -/
@[simp]
theorem weilDegreeAbelianization_weilArtinMap (x : Kˣ) :
    weilDegreeAbelianization K (weilArtinMap K x) = normalizedValuation K x := by
  apply zHat.ofInt_injective
  rw [← unramifiedCoordinate_weilToAbsoluteAbelianization,
    weilToAbsoluteAbelianization_weilArtinMap, unramifiedCoordinate_artinMap]

/-- The local Artin map into the abelianized Weil group is continuous. -/
theorem continuous_weilArtinMap : Continuous (weilArtinMap K) := by
  -- The topology of `W_K^ab` is induced by `x ↦ (x, deg x)` into `G_K^ab × ℤ`.
  have hΦ := isEmbedding_weilToAbsoluteAbelianization_prod_weilDegreeAbelianization K
  refine hΦ.continuous_iff.2 ?_
  convert (continuous_artinMap K).prodMk (continuous_normalizedValuation K) using 1
  ext x <;> simp

/-- **Every class of the abelianized Weil group is an Artin symbol**: the local Artin map
`Kˣ → W_K^ab` is surjective. -/
theorem surjective_weilArtinMap : Function.Surjective (weilArtinMap K) := fun y ↦ by
  obtain ⟨x, hx⟩ : weilToAbsoluteAbelianization K y ∈ (artinMap K).range := by
    rw [range_artinMap, ← range_weilToAbsoluteAbelianization]
    exact ⟨y, rfl⟩
  exact ⟨x, injective_weilToAbsoluteAbelianization K (by simpa using hx)⟩

/-- The local Artin map into the abelianized Weil group is open. This is the open mapping theorem
for the continuous surjection `weilArtinMap K` from the σ-compact group `Kˣ` onto the locally
compact group `W_K^ab`. -/
theorem isOpenMap_weilArtinMap : IsOpenMap (weilArtinMap K) :=
  (weilArtinMap K).isOpenMap_of_sigmaCompact (surjective_weilArtinMap K)
    (continuous_weilArtinMap K)

/-- The local Artin map into the abelianized Weil group has the same kernel as the absolute local
Artin map, namely the intersection of the norm subgroups (`ker_artinMap_eq_iInf`). -/
theorem ker_weilArtinMap : (weilArtinMap K).ker = (artinMap K).ker := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← weilToAbsoluteAbelianization_weilArtinMap,
    map_eq_one_iff _ (injective_weilToAbsoluteAbelianization K)]

/-! ### Functoriality -/

section Functoriality

variable {K}

/-- An element of the Weil group represents `weilArtinMap K x` in `W_K^ab` exactly when it
represents the Artin symbol of `x` in `G_K^ab`. -/
theorem mk_eq_weilArtinMap_iff {w : WeilGroup K} {x : Kˣ} :
    (w : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x ↔
      (weilToAbsolute K w : Field.absoluteGaloisGroupAbelianization K) = artinMap K x := by
  rw [← (injective_weilToAbsoluteAbelianization K).eq_iff, weilToAbsoluteAbelianization_mk,
    weilToAbsoluteAbelianization_weilArtinMap]

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] (ι : L →ₐ[K] SeparableClosure K)

/-- **Norm functoriality of the Artin map into the Weil group.** If `w ∈ W_L` represents the Artin
symbol of `x ∈ Lˣ`, then its image in `W_K` represents the Artin symbol of the norm `N_{L/K} x`. -/
theorem mk_weilTransfer_eq_weilArtinMap_normUnits {w : WeilGroup L} {x : Lˣ}
    (hw : (w : TopologicalAbelianization (WeilGroup L)) = weilArtinMap L x) :
    (weilTransfer K L ι w : TopologicalAbelianization (WeilGroup K)) =
      weilArtinMap K (Algebra.normUnits K x) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  rw [mk_eq_weilArtinMap_iff, weilToAbsolute_weilTransfer]
  exact artinMap_norm (K := K) L ι x _ (mk_eq_weilArtinMap_iff.1 hw)

/-- **Transfer functoriality of the Artin map into the Weil group.** The image of `W_L` in `W_K` has
finite index, so there is a transfer `W_K → W_L^ab`. If `w ∈ W_K` represents the Artin symbol of
`x ∈ Kˣ`, then the transfer of `w` is the Artin symbol of `x` as an element of `Lˣ`. -/
theorem transfer_eq_weilArtinMap_unitsMap {w : WeilGroup K} {x : Kˣ}
    (hw : (w : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x) :
    MonoidHom.transfer ((QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
        (MonoidHom.ofInjective (injective_weilTransfer K L ι)).symm.toMonoidHom) w =
      weilArtinMap L (Units.map (algebraMap K L : K →* L) x) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  apply injective_weilToAbsoluteAbelianization L
  rw [weilToAbsoluteAbelianization_weilArtinMap,
    ← transfer_eq_artinMap_unitsMap L ι x _ (mk_eq_weilArtinMap_iff.1 hw)]
  refine Eq.trans ?_ (MonoidHom.transfer_comp_ofInjective_symm_apply (injective_weilTransfer K L ι)
    (injective_absoluteGaloisGroupExtend K L ι) (f := weilToAbsolute K)
    (ϕ := (weilToAbsoluteAbelianization L : _ →* _).comp
      (QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure)) ?_ ?_ ?_ w)
  · -- The outer homomorphism is `W_L^ab → G_L^ab`, by definition of `comp`.
    rw [MonoidHom.comp_assoc, MonoidHom.transfer_comp]
    rfl
  · intro q
    -- The coset `g U` is open, so it meets the dense image of `W_K`.
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨x, u, hu, rfl⟩ := (denseRange_weilToAbsolute K).exists_mul_eq
      (isOpen_range_absoluteGaloisGroupExtend K L ι) g
    exact ⟨x, QuotientGroup.eq.2 (by simpa using hu)⟩
  · intro g
    rw [range_weilTransfer, Subgroup.mem_comap]
  · intro w' τ h
    rw [weilToAbsolute_weilTransfer] at h
    obtain rfl := injective_absoluteGaloisGroupExtend K L ι h
    exact (weilToAbsoluteAbelianization_mk L w').symm

/-- **Equivariance of the Artin map into the Weil group.** Let `L/K` be normal. If `τ ∈ W_L`
represents the Artin symbol of `x ∈ Lˣ`, then the conjugate of `τ` by `w ∈ W_K` represents the Artin
symbol of `g x`, for `g` the image of `w` in `Gal(L/K)`. -/
theorem mk_eq_weilArtinMap_smul [Normal K L] {w : WeilGroup K} {τ τ' : WeilGroup L} {x : Lˣ}
    (hτ : (τ : TopologicalAbelianization (WeilGroup L)) = weilArtinMap L x)
    (hτ' : weilTransfer K L ι τ' = w * weilTransfer K L ι τ * w⁻¹) :
    (τ' : TopologicalAbelianization (WeilGroup L)) =
      weilArtinMap L (weilRestrict K L ι w • x) := by
  have : FiniteDimensional K L := finite_of_valuativeExtension K L
  rw [mk_eq_weilArtinMap_iff] at hτ ⊢
  rw [weilRestrict_apply]
  refine mk_eq_artinMap_smul ι (weilToAbsolute K w) hτ ?_
  rw [← weilToAbsolute_weilTransfer, hτ', map_mul, map_mul, map_inv, weilToAbsolute_weilTransfer]

section Tower

variable {M : Type} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [ValuativeExtension K M]

/-- **The inclusions of Weil groups in a tower.** Let `K ⊆ L ⊆ M` with `M` embedded in `Kˢ` by `κ`.
For a suitable embedding `j` of `M` in `Lˢ`, the composite `W_M → W_L → W_K` is the inclusion
`W_M → W_K` up to an automorphism `e` of `W_M`. The automorphism `e` is the conjugation by an
element of `G_M`, so it is trivial on `W_M^ab`. -/
theorem exists_forall_weilTransfer_eq_weilTransfer_weilTransfer [ValuativeExtension L M]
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

/-- **Norm functoriality in a tower.** Let `K ⊆ L ⊆ M` with `M` embedded in `Kˢ` by `κ`. If
`w ∈ W_M` represents the Artin symbol of `x ∈ Mˣ`, then the image of `w` in `W_K` is the image of an
element of `W_L` that represents the Artin symbol of `N_{M/L} x`. -/
theorem exists_weilTransfer_eq_and_mk_eq_weilArtinMap_normUnits
    (κ : M →ₐ[K] SeparableClosure K) {w : WeilGroup M} {x : Mˣ}
    (hw : (w : TopologicalAbelianization (WeilGroup M)) = weilArtinMap M x) :
    ∃ v : WeilGroup L,
      weilTransfer K L (κ.comp (IsScalarTower.toAlgHom K L M)) v = weilTransfer K M κ w ∧
        (v : TopologicalAbelianization (WeilGroup L)) = weilArtinMap L (Algebra.normUnits L x) := by
  have : FiniteDimensional K M := finite_of_valuativeExtension K M
  have : ValuativeExtension L M := .of_isNonarchimedeanLocalField L M
  obtain ⟨j, e, he, hj⟩ :=
    exists_forall_weilTransfer_eq_weilTransfer_weilTransfer (L := L) κ
  refine ⟨weilTransfer L M j (e.symm w), ?_, mk_weilTransfer_eq_weilArtinMap_normUnits j ?_⟩
  · rw [← hj, e.apply_symm_apply]
  · rw [← he, e.apply_symm_apply, hw]

end Tower

end Functoriality

end TauCeti.ClassFieldTheory
