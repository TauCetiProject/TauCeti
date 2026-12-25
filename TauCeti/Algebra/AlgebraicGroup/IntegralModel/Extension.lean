/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.RingTheory.StrictHenselization.ResidueField
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra
import TauCeti.RingTheory.Smooth.StrictHenselianPoint
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# The Bruhat–Tits extension principle

Let `O` be a discrete valuation ring with fraction field `K`, and let `𝒢` and `𝒢'` be smooth affine
models over `O` of affine groups `G` and `G'` over `K`. The extension principle says that `𝒢` is
determined by its points over a strictly henselian extension of `O`: a homomorphism `φ : G → G'`
extends to a homomorphism `𝒢 → 𝒢'` over `O` exactly when it carries `𝒢(B)` into `𝒢'(B)`, and the
extension is then unique. Here `B` is a strictly henselian local `O`-subalgebra of a commutative
`K`-algebra `L`, with `O → B` a local homomorphism. Consequently two models of the same group with
the same points `𝒢(B) = 𝒢'(B)` in `G(L)` are isomorphic, by a unique isomorphism over `G`.

There are two main cases. If `O` is itself strictly henselian, take `B = O` and `L = K`; then `𝒢(B)`
is the group `𝒢(O)` of integral points. In general take for `B` a strict henselization `O^sh` of `O`
and for `L` its fraction field `K^sh`.

The coordinate algebra of `𝒢` is itself determined by the points: `O[𝒢]` consists of the functions
`h` on `G` with `h(𝒢(B)) ⊆ B`. The statement about algebras, without group structures, is
`TauCeti.IsStrictlyHenselianLocalRing.existsUnique_map_eq_iff_forall_algHom`. A map of coordinate
algebras whose scalar extension to `K` is a Hopf map is itself a Hopf map
(`BialgHom.ofBaseChange`).

## Main results

* `TauCeti.IntegralModel.extend_iff`: over a strictly henselian discrete valuation ring, a
  homomorphism of generic fibers extends, uniquely, exactly when it preserves integral points.
* `TauCeti.IntegralModel.SmoothModel.exists_one_tmul_eq_iff_forall_mem_pointsIn`,
  `TauCeti.IntegralModel.SmoothModel.exists_one_tmul_eq_iff_forall_mem_integralPoints`: the
  coordinate algebra `O[𝒢]` consists of the functions on `G` that are integral on `𝒢(B)`, or on
  `𝒢(O)` when `O` is strictly henselian.
* `TauCeti.IntegralModel.SmoothModel.existsUnique_extend_iff`: the extension principle for models,
  with points in a strictly henselian extension `B`.
* `TauCeti.IntegralModel.SmoothModel.existsUnique_extend_iff_strictHenselization`: the case of the
  strict henselization, over an arbitrary discrete valuation ring.
* `TauCeti.IntegralModel.SmoothModel.nonempty_hom_iff_pointsIn_le`,
  `TauCeti.IntegralModel.SmoothModel.nonempty_iso_iff_pointsIn_eq`: morphisms and isomorphisms of
  models of the same group are detected by their points in `B`.
* `TauCeti.IntegralModel.SmoothModel.nonempty_hom_iff_integralPoints_le`,
  `TauCeti.IntegralModel.SmoothModel.eq_of_integralPoints_eq`: the same over a strictly henselian
  discrete valuation ring, in terms of integral points.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.7.1–1.7.6, pp. 37–39.
-/

public section

open CategoryTheory IsLocalRing TensorProduct

namespace TauCeti.IntegralModel

universe u

section Subalgebra

variable {O K : Type*} [CommRing O] [CommRing K] [Algebra O K] [FaithfulSMul O K]

/-- If `O → K` is injective, the image in `K` of a strictly henselian local ring `O` is strictly
henselian. -/
private theorem isStrictlyHenselianLocalRing_bot [IsStrictlyHenselianLocalRing O] :
    IsStrictlyHenselianLocalRing (⊥ : Subalgebra O K) :=
  (Algebra.ofId O K).isStrictlyHenselianLocalRing_range (FaithfulSMul.algebraMap_injective O K)

/-- If `O → K` is injective, the map from `O` to its image in `K` is local. -/
private theorem isLocalHom_algebraMap_bot : IsLocalHom (algebraMap O (⊥ : Subalgebra O K)) :=
  have : IsLocalHom (algebraMap O O) := ⟨fun _ h ↦ h⟩
  (Algebra.ofId O K).isLocalHom_algebraMap_range (FaithfulSMul.algebraMap_injective O K)

end Subalgebra

/-- Let `O^sh` be the strict henselization of a discrete valuation ring `O` with fraction field `K`,
and `L` a nontrivial `K`-algebra that is compatibly an `O^sh`-algebra. Then `O^sh → L` is injective,
its image is strictly henselian, and the map from `O` to the image is local. -/
private theorem isStrictlyHenselianLocalRing_range_and_isLocalHom {O : Type u} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] (Ω : Type u) [Field Ω] [Algebra O Ω] [Algebra (ResidueField O) Ω]
    [IsScalarTower O (ResidueField O) Ω] [IsSepClosure (ResidueField O) Ω]
    (L : Type*) [CommRing L] [Nontrivial L] [Algebra K L] [Algebra O L] [IsScalarTower O K L]
    [Algebra (StrictHenselization.algebra O Ω) L]
    [IsScalarTower O (StrictHenselization.algebra O Ω) L] :
    IsStrictlyHenselianLocalRing
        (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L).range ∧
      IsLocalHom (algebraMap O
        (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L).range) := by
  have : IsLocalHom (algebraMap O Ω) := by
    rw [IsScalarTower.algebraMap_eq O (ResidueField O) Ω, ResidueField.algebraMap_eq]
    infer_instance
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L) := by
    refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ by_contra fun hs0 ↦ ?_
    -- Up to a unit, `s` is a power of a uniformizer `ϖ` of `O`, which is invertible in `L`.
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0
      (StrictHenselization.irreducible_algebraMap O Ω hϖ)
    have hϖL : IsUnit (algebraMap O L ϖ) := by
      rw [IsScalarTower.algebraMap_apply O K L]
      exact (IsUnit.mk0 _ (by simpa using hϖ.ne_zero)).map (algebraMap K L)
    refine not_isUnit_zero (M₀ := L) (hs ▸ ?_)
    rw [map_mul, map_pow, AlgHom.commutes]
    exact (u.isUnit.map _).mul (hϖL.pow n)
  exact ⟨AlgHom.isStrictlyHenselianLocalRing_range _ hinj,
    AlgHom.isLocalHom_algebraMap_range _ hinj⟩

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

section Coordinate

variable {A A' : FiniteTypeCommHopfAlgCat.{u, u} O} [Algebra.Smooth O A]

/-- **The Bruhat–Tits extension principle, in coordinates.** Let `𝒢 = Spec A` be a smooth affine
group scheme over a discrete valuation ring `O` with fraction field `K`, `𝒢' = Spec A'` an affine
group scheme of finite type over `O`, and `B` a strictly henselian local `O`-subalgebra of a
commutative `K`-algebra `L` with `O → B` local. A homomorphism of generic fibers `𝒢_K → 𝒢'_K`
extends to a homomorphism `𝒢 → 𝒢'`, which is then unique, exactly when it carries points of `𝒢` with
values in `B` to points of `𝒢'` with values in `B` ([Bruhat–Tits II], 1.7.1–1.7.6). -/
theorem existsUnique_baseChangeMap_eq_iff {L : Type*} [CommRing L] [Algebra K L] [Algebra O L]
    [IsScalarTower O K L] (B : Subalgebra O L) [IsStrictlyHenselianLocalRing B]
    [IsLocalHom (algebraMap O B)]
    (f : FiniteTypeCommHopfAlgCat.baseChange (K := K) A' ⟶
      FiniteTypeCommHopfAlgCat.baseChange (K := K) A) :
    (∃! F : A' ⟶ A, FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F = f) ↔
      ∀ g : WithConv (K ⊗[O] A →ₐ[K] L), (∀ a : A, g (1 ⊗ₜ[O] a) ∈ B) →
        ∀ a' : A', g (FiniteTypeCommHopfAlgCat.toBialgHom f (1 ⊗ₜ[O] a')) ∈ B := by
  have hK := FaithfulSMul.algebraMap_injective O K
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨F, rfl, -⟩ g hg a'
    rw [FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul]
    exact hg _
  obtain ⟨F₀, hF₀, -⟩ := (IsStrictlyHenselianLocalRing.existsUnique_map_eq_iff_forall_algHom B
    (FiniteTypeCommHopfAlgCat.toBialgHom f).toAlgHom).mpr fun y hy ↦ h (.toConv y) hy
  -- The map of algebras `F₀` is a Hopf map because its scalar extension `f` is.
  let F : A' ⟶ A := ObjectProperty.homMk <| _root_.CommHopfAlgCat.ofHom <|
    BialgHom.ofBaseChange hK F₀ (FiniteTypeCommHopfAlgCat.toBialgHom f) fun a' ↦ by
      simpa using (DFunLike.congr_fun hF₀ (1 ⊗ₜ[O] a')).symm
  have hFF₀ (a' : A') : FiniteTypeCommHopfAlgCat.toBialgHom F a' = F₀ a' :=
    BialgHom.ofBaseChange_apply hK F₀ _ _ a'
  have hF : FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F = f :=
    FiniteTypeCommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <| by
      rw [← hF₀]
      refine Algebra.TensorProduct.ext' fun s a' ↦ ?_
      rw [BialgHom.coe_toAlgHom, FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul, hFF₀,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact ⟨F, hF, fun F' hF' ↦ ObjectProperty.hom_ext _ <|
    CommHopfAlgCat.baseChangeMap_injective_hom (H := A'.obj) (L := A.obj) hK <|
      congrArg (fun φ ↦ φ.hom) (hF'.trans hF.symm)⟩

/-- **The Bruhat–Tits extension principle over a strictly henselian base.** Let `𝒢 = Spec A` be a
smooth affine group scheme and `𝒢' = Spec A'` an affine group scheme of finite type over a strictly
henselian discrete valuation ring `O` with fraction field `K`. A homomorphism of generic fibers
`f : 𝒢_K → 𝒢'_K` extends to a homomorphism `𝒢 → 𝒢'`, which is then unique, exactly when
`f(𝒢(O)) ⊆ 𝒢'(O)` ([Bruhat–Tits II], 1.7.3 c) and 1.7.6). -/
theorem extend_iff [IsStrictlyHenselianLocalRing O]
    (f : FiniteTypeCommHopfAlgCat.baseChange (K := K) A' ⟶
      FiniteTypeCommHopfAlgCat.baseChange (K := K) A) :
    (∃! F : A' ⟶ A, FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F = f) ↔
      ∀ g ∈ integralPoints O K A,
        BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom f) g ∈ integralPoints O K A' := by
  have := isStrictlyHenselianLocalRing_bot (O := O) (K := K)
  have := isLocalHom_algebraMap_bot (O := O) (K := K)
  rw [existsUnique_baseChangeMap_eq_iff (⊥ : Subalgebra O K) f]
  simp only [mem_integralPoints_iff, BialgHom.mapDomain_apply_apply, Algebra.mem_bot,
    RingHom.mem_rangeS, Set.mem_range]

end Coordinate

namespace SmoothModel

section PointsIn

variable {L : Type*} [CommRing L] [Algebra K L] [Algebra O L] [IsScalarTower O K L]
  (B : Subalgebra O L) [IsStrictlyHenselianLocalRing B] [IsLocalHom (algebraMap O B)]

/-- **The coordinate algebra of a smooth model consists of the functions that are integral on its
strictly henselian points.** Let `𝒢` be a smooth model over a discrete valuation ring `O` of an
affine group `G = Spec H` over its fraction field `K`, and `B` a strictly henselian local
`O`-subalgebra of a commutative `K`-algebra `L` with `O → B` local. A function `h ∈ H` on `G` comes
from `O[𝒢]` exactly when `h(𝒢(B)) ⊆ B` ([Bruhat–Tits II], 1.7.1–1.7.3). -/
theorem exists_one_tmul_eq_iff_forall_mem_pointsIn {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    (𝒢 : SmoothModel O K H) (h : H) :
    (∃ a : 𝒢.coord,
        FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a) = h) ↔
      ∀ g ∈ 𝒢.pointsIn B, g h ∈ B := by
  refine ⟨?_, fun hh ↦ ?_⟩
  · rintro ⟨a, rfl⟩ g hg
    exact (𝒢.mem_pointsIn_iff B).mp hg a
  have hih (z : K ⊗[O] 𝒢.coord) : FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv
      (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom z) = z :=
    FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso z
  -- Apply the criterion for algebras to the function on `Spec (K ⊗[O] O[𝒢])` given by `h`.
  obtain ⟨a, ha⟩ := (IsStrictlyHenselianLocalRing.mem_range_includeRight_iff_forall_algHom B
    (f := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv h)).mpr fun y hy ↦ by
      simpa using hh (BialgHom.mapDomain
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) (.toConv y))
        ((𝒢.mem_pointsIn_iff B).mpr fun a ↦ by simpa [hih] using hy a)
  refine ⟨a, (congrArg _ ha).trans ?_⟩
  exact FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso h

/-- **The Bruhat–Tits extension principle.** Let `𝒢` and `𝒢'` be smooth models over a discrete
valuation ring `O` of affine groups `G = Spec H` and `G' = Spec H'` over its fraction field `K`, and
let `B` be a strictly henselian local `O`-subalgebra of a commutative `K`-algebra `L` with `O → B`
local. A homomorphism `φ : G → G'` extends to a homomorphism `𝒢 → 𝒢'` over `O`, which is then
unique, exactly when it carries `𝒢(B)` into `𝒢'(B)` ([Bruhat–Tits II], 1.7.1–1.7.6). -/
theorem existsUnique_extend_iff {H H' : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)
    (𝒢' : SmoothModel O K H') (φ : H' ⟶ H) :
    (∃! F : 𝒢'.coord ⟶ 𝒢.coord, FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F ≫
        𝒢.genericFiberIso.hom = 𝒢'.genericFiberIso.hom ≫ φ) ↔
      ∀ g ∈ 𝒢.pointsIn B,
        BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom φ) g ∈ 𝒢'.pointsIn B := by
  have hF (F : 𝒢'.coord ⟶ 𝒢.coord) : FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F ≫
      𝒢.genericFiberIso.hom = 𝒢'.genericFiberIso.hom ≫ φ ↔
        FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F =
          𝒢'.genericFiberIso.hom ≫ φ ≫ 𝒢.genericFiberIso.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
  simp only [hF]
  rw [existsUnique_baseChangeMap_eq_iff B]
  simp only [mem_pointsIn_iff, BialgHom.mapDomain_apply_apply]
  -- Points of `G` and of the generic fiber of `𝒢` correspond under `𝒢.genericFiberIso`.
  have hhi (z : H) : FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom
      (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv z) = z :=
    FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso z
  have hih (z : K ⊗[O] 𝒢.coord) : FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv
      (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom z) = z :=
    FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso z
  refine ⟨fun h g hg a' ↦ ?_, fun h g hg a' ↦ ?_⟩
  · simpa [hhi] using h
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) g)
        (fun a ↦ by simpa using hg a) a'
  · simpa using h
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) g)
        (fun a ↦ by simpa [hih] using hg a) a'

variable {H : FiniteTypeCommHopfAlgCat.{u, u} K} {𝒢 𝒢' : SmoothModel O K H}

/-- Let `𝒢` and `𝒢'` be smooth models of the same group `G` over a discrete valuation ring `O`, and
`B` a strictly henselian local extension of `O`. There is a morphism of models `𝒢' → 𝒢` exactly when
`𝒢'(B) ≤ 𝒢(B)`; it is unique by `SmoothModel.Hom.instSubsingleton`. -/
theorem nonempty_hom_iff_pointsIn_le : Nonempty (Hom 𝒢 𝒢') ↔ 𝒢'.pointsIn B ≤ 𝒢.pointsIn B := by
  refine ⟨fun ⟨f⟩ ↦ f.pointsIn_le B, fun h ↦ ?_⟩
  obtain ⟨F, hF, -⟩ := (existsUnique_extend_iff B 𝒢' 𝒢 (𝟙 H)).mpr fun g hg ↦ by
    simpa using h hg
  exact ⟨CostructuredArrow.homMk F (by simpa using hF)⟩

/-- **A smooth model is determined by its strictly henselian points.** Let `𝒢` and `𝒢'` be smooth
models of the same group `G` over a discrete valuation ring `O`, and `B` a strictly henselian local
extension of `O`. The models are isomorphic exactly when `𝒢(B) = 𝒢'(B)`; the isomorphism is unique
by `SmoothModel.Hom.instSubsingleton`. -/
theorem nonempty_iso_iff_pointsIn_eq :
    Nonempty (𝒢.toCostructuredArrow ≅ 𝒢'.toCostructuredArrow) ↔
      𝒢.pointsIn B = 𝒢'.pointsIn B := by
  refine ⟨fun ⟨e⟩ ↦ le_antisymm (Hom.pointsIn_le e.inv B) (Hom.pointsIn_le e.hom B), fun h ↦ ?_⟩
  obtain ⟨f⟩ := (nonempty_hom_iff_pointsIn_le B (𝒢 := 𝒢) (𝒢' := 𝒢')).mpr h.ge
  obtain ⟨f'⟩ := (nonempty_hom_iff_pointsIn_le B (𝒢 := 𝒢') (𝒢' := 𝒢)).mpr h.le
  exact ⟨⟨f, f', Subsingleton.elim (α := Hom 𝒢 𝒢) _ _, Subsingleton.elim (α := Hom 𝒢' 𝒢') _ _⟩⟩

end PointsIn

section IntegralPoints

variable [IsStrictlyHenselianLocalRing O] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
  {𝒢 𝒢' : SmoothModel O K H}

/-- Over a strictly henselian discrete valuation ring `O`, the coordinate algebra of a smooth model
`𝒢` consists of the functions `h` on its generic fiber with `h(𝒢(O)) ⊆ O`
([Bruhat–Tits II], 1.7.1–1.7.3). -/
theorem exists_one_tmul_eq_iff_forall_mem_integralPoints (𝒢 : SmoothModel O K H) (h : H) :
    (∃ a : 𝒢.coord,
        FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a) = h) ↔
      ∀ g ∈ 𝒢.integralPoints, g h ∈ (algebraMap O K).range := by
  have := isStrictlyHenselianLocalRing_bot (O := O) (K := K)
  have := isLocalHom_algebraMap_bot (O := O) (K := K)
  rw [exists_one_tmul_eq_iff_forall_mem_pointsIn (⊥ : Subalgebra O K),
    ← integralPoints_eq_pointsIn_bot]
  simp only [Algebra.mem_bot, Set.mem_range, RingHom.mem_range]

/-- Over a strictly henselian discrete valuation ring `O`, there is a morphism `𝒢' → 𝒢` between two
smooth models of the same group exactly when `𝒢'(O) ≤ 𝒢(O)`. -/
theorem nonempty_hom_iff_integralPoints_le :
    Nonempty (Hom 𝒢 𝒢') ↔ 𝒢'.integralPoints ≤ 𝒢.integralPoints := by
  have := isStrictlyHenselianLocalRing_bot (O := O) (K := K)
  have := isLocalHom_algebraMap_bot (O := O) (K := K)
  rw [integralPoints_eq_pointsIn_bot, integralPoints_eq_pointsIn_bot]
  exact nonempty_hom_iff_pointsIn_le _

/-- **Over a strictly henselian discrete valuation ring `O`, a smooth model is determined by its
integral points**: two smooth models of the same group with `𝒢(O) = 𝒢'(O)` are isomorphic as models.
The isomorphism is unique by `SmoothModel.Hom.instSubsingleton`. -/
theorem eq_of_integralPoints_eq (h : 𝒢.integralPoints = 𝒢'.integralPoints) :
    Nonempty (𝒢.toCostructuredArrow ≅ 𝒢'.toCostructuredArrow) := by
  have := isStrictlyHenselianLocalRing_bot (O := O) (K := K)
  have := isLocalHom_algebraMap_bot (O := O) (K := K)
  rw [integralPoints_eq_pointsIn_bot, integralPoints_eq_pointsIn_bot] at h
  exact (nonempty_iso_iff_pointsIn_eq _).mpr h

end IntegralPoints

section StrictHenselization

variable (Ω : Type u) [Field Ω] [Algebra O Ω] [Algebra (ResidueField O) Ω]
  [IsScalarTower O (ResidueField O) Ω] [IsSepClosure (ResidueField O) Ω]
  (L : Type*) [CommRing L] [Nontrivial L] [Algebra K L] [Algebra O L] [IsScalarTower O K L]
  [Algebra (StrictHenselization.algebra O Ω) L]
  [IsScalarTower O (StrictHenselization.algebra O Ω) L]

/-- **The Bruhat–Tits extension principle over a discrete valuation ring.** Let `𝒢` and `𝒢'` be
smooth models over a discrete valuation ring `O` of affine groups `G` and `G'` over its fraction
field `K`. Let `O^sh` be the strict henselization of `O` at a separable closure `Ω` of its residue
field, and `L` a nontrivial `K`-algebra that is compatibly an `O^sh`-algebra, for instance the
fraction field of `O^sh`; then `O^sh → L` is injective, and `𝒢(O^sh)` is a subgroup of `G(L)`. A
homomorphism `φ : G → G'` extends to a homomorphism `𝒢 → 𝒢'` over `O`, which is then unique, exactly
when it carries `𝒢(O^sh)` into `𝒢'(O^sh)` ([Bruhat–Tits II], 1.7.1–1.7.6). -/
theorem existsUnique_extend_iff_strictHenselization {H H' : FiniteTypeCommHopfAlgCat.{u, u} K}
    (𝒢 : SmoothModel O K H) (𝒢' : SmoothModel O K H') (φ : H' ⟶ H) :
    (∃! F : 𝒢'.coord ⟶ 𝒢.coord, FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) F ≫
        𝒢.genericFiberIso.hom = 𝒢'.genericFiberIso.hom ≫ φ) ↔
      ∀ g ∈ 𝒢.pointsIn (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L).range,
        BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom φ) g ∈
          𝒢'.pointsIn (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L).range := by
  obtain ⟨_, _⟩ := isStrictlyHenselianLocalRing_range_and_isLocalHom (O := O) K Ω L
  exact existsUnique_extend_iff _ 𝒢 𝒢' φ

/-- **A smooth model over a discrete valuation ring is determined by its points over the strict
henselization.** Two smooth models `𝒢` and `𝒢'` of the same group over `O` are isomorphic as models
exactly when `𝒢(O^sh) = 𝒢'(O^sh)`, as subgroups of `G(L)` for a nontrivial `K`-algebra `L` that is
compatibly an `O^sh`-algebra, such as the fraction field of `O^sh`. -/
theorem nonempty_iso_iff_pointsIn_strictHenselization_eq {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    {𝒢 𝒢' : SmoothModel O K H} :
    Nonempty (𝒢.toCostructuredArrow ≅ 𝒢'.toCostructuredArrow) ↔
      𝒢.pointsIn (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L).range =
        𝒢'.pointsIn (IsScalarTower.toAlgHom O (StrictHenselization.algebra O Ω) L).range := by
  obtain ⟨_, _⟩ := isStrictlyHenselianLocalRing_range_and_isLocalHom (O := O) K Ω L
  exact nonempty_iso_iff_pointsIn_eq _

end StrictHenselization

end SmoothModel

end TauCeti.IntegralModel
