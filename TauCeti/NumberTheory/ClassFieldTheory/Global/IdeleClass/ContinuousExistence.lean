/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteExistence
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.UnitFiltration

/-!
# Continuous existence theorem on the finite ideles

For a number field `K` and a continuous homomorphism `θ : 𝔸_{K,f}^× →* C` into a `T₁` space `C`
with a group structure that vanishes on the principal finite ideles `K^×`, there exists a unique
continuous homomorphism `μ : G_K^ab →* C` such that `μ ∘ Art_K = θ`
(`TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`).

This lifts the open-kernel existence theorem
(`TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`) from discrete
targets to arbitrary `T₁` targets, and requires neither `[IsTopologicalGroup C]` nor that `K` be
totally complex.

## Proof

1. **Open-subgroup basis at `1` in `𝔸_{K,f}^×`**: `𝔸_{K,f}^×` is a nonarchimedean group
   (`IsDedekindDomain.FiniteAdeleRing.instNonarchimedeanGroupUnits`), so every neighbourhood of `1`
   contains an open subgroup.
2. **Kernel containment**
   (`coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding`): for any open subgroup `U` of
   `𝔸_{K,f}^×`, applying `exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker` to the quotient by
   `K^× · U` places `ker Art_K` inside `K^× · U`. Varying `U` over the open-subgroup basis yields
   `ker Art_K ⊆ closure K^×`. Since `C` is `T₁`, `ker θ = θ⁻¹({1})` is closed and contains `K^×`,
   hence contains `ker Art_K`.
3. **Compact slice and continuity**: by `exists_isCompact_surjOn_finiteIdeleArtinMap`, `Art_K`
   maps a compact subset `S ⊆ 𝔸_{K,f}^×` continuously onto the Hausdorff group `G_K^ab` (in
   particular, `surjective_finiteIdeleArtinMap`). A continuous surjection from a compact space to a
   Hausdorff space is a closed map, hence a quotient map, which transfers continuity of `θ` on `S`
   to the unique factor `μ` on `G_K^ab`.

## Main results

* `TauCeti.ClassFieldTheory.coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding`:
  the kernel of `finiteIdeleArtinMap K` lies in the closure of the principal finite ideles.
* `TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`:
  every continuous homomorphism `θ : 𝔸_{K,f}^× →* C` into a `T₁` space with group structure,
  trivial on `K^×`, factors uniquely through `finiteIdeleArtinMap K` via a continuous homomorphism
  `μ : G_K^ab →* C`.
* `ContinuousMonoidHom.finiteIdeleArtinLift`: this homomorphism `μ`, as a function of a bundled
  continuous homomorphism `θ`.
* `ContinuousMonoidHom.finiteIdeleArtinLift_absoluteGlobalArtinMap`: the value of `μ` at the Artin
  symbol of a full idele, in the arithmetic normalization.

## Provenance

Follows `New.exists_comp_artinMap` in `src/Lib/ClassField/Global/ExistenceTheorem.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized to arbitrary number fields `K` (dropping the totally-complex
assumption) and to arbitrary `[Group C] [TopologicalSpace C] [T1Space C]` (dropping
`[IsTopologicalGroup C]`), proved directly on Tau Ceti's global class formation and open-kernel
existence theorem.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Topology
open scoped RestrictedProduct

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **Kernel of the finite-idele Artin map.** Every finite idele killed by `finiteIdeleArtinMap K`
lies in the closure of the principal finite ideles `K^×`. -/
theorem coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding :
    ((finiteIdeleArtinMap K).ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆
      closure ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :
        Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  intro a ha
  rw [mem_closure_iff_nhds]
  intro W hW
  have hW1 : (a * ·) ⁻¹' W ∈ 𝓝 (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    have hcont : Tendsto (fun u : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ a * u) (𝓝 1) (𝓝 a) := by
      simpa only [mul_one] using ((continuous_const_mul a).continuousAt (x := 1)).tendsto
    exact hcont hW
  obtain ⟨U, hU_sub⟩ := NonarchimedeanGroup.is_nonarchimedean _ hW1
  set P := (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range
  set H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ := P ⊔ U.toSubgroup
  have hH_open : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono le_sup_right U.isOpen
  set q := QuotientGroup.mk' H with hq_def
  have hq_ker : IsOpen (q.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [hq_def, QuotientGroup.ker_mk']
    exact hH_open
  have hq_triv (x : Kˣ) : q (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨x, rfl⟩)
  obtain ⟨μ, -, hμ⟩ := exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker q hq_triv hq_ker
  have haH : a ∈ H := by
    rw [← QuotientGroup.ker_mk' H, ← hq_def, MonoidHom.mem_ker, ← hμ, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp (SetLike.mem_coe.mp ha), map_one]
  obtain ⟨p, hp, u, hu, hpu⟩ := Subgroup.mem_sup.mp haH
  refine ⟨p, ?_, hp⟩
  have hpu_inv : p = a * u⁻¹ := eq_mul_inv_of_mul_eq hpu
  rw [hpu_inv]
  exact hU_sub (U.toSubgroup.inv_mem hu)

/-- **Continuous existence theorem on the finite ideles.** For any number field `K`, any group `C`
equipped with a `T₁` topology, and any continuous homomorphism `θ : 𝔸_{K,f}^× →* C` trivial on
`K^×`, there exists a unique continuous homomorphism `μ : G_K^ab →* C` satisfying
`μ ∘ Art_K = θ`. -/
theorem existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    {C : Type*} [Group C] [TopologicalSpace C] [T1Space C]
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C) (hθ_cont : Continuous θ)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    ∃! μ : Field.absoluteGaloisGroupAbelianization K →* C,
      Continuous μ ∧ μ.comp (finiteIdeleArtinMap K) = θ := by
  obtain ⟨S, hS_compact, hS_surj⟩ := exists_isCompact_surjOn_finiteIdeleArtinMap K
  have hsurj : Function.Surjective (finiteIdeleArtinMap K) := surjective_finiteIdeleArtinMap K
  have hker_closed : IsClosed (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hθ_cont
  have hker : (finiteIdeleArtinMap K).ker ≤ θ.ker := by
    intro a ha
    have hP : ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :
        Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆ (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
      rintro _ ⟨x, rfl⟩
      exact SetLike.mem_coe.mpr (MonoidHom.mem_ker.mpr (hθ x))
    exact closure_minimal hP hker_closed
      (coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding ha)
  let μ : Field.absoluteGaloisGroupAbelianization K →* C :=
    (finiteIdeleArtinMap K).liftOfSurjective hsurj ⟨θ, hker⟩
  have hμ_comp : μ.comp (finiteIdeleArtinMap K) = θ :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  have hμ_cont : Continuous μ := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
    let f : S → Field.absoluteGaloisGroupAbelianization K := S.domRestrict (finiteIdeleArtinMap K)
    have hf_cont : Continuous f := (continuous_finiteIdeleArtinMap K).comp continuous_subtypeVal
    have hf_surj : Function.Surjective f := Set.surjOn_iff_surjective.mp hS_surj
    have hf_quot : Topology.IsQuotientMap f := hf_cont.isClosedMap.isQuotientMap hf_cont hf_surj
    rw [hf_quot.continuous_iff]
    have hcomp : μ ∘ f = θ ∘ Subtype.val := funext fun x ↦ by
      simpa only [Function.comp_apply, MonoidHom.comp_apply, f, Set.domRestrict_apply] using
        DFunLike.congr_fun hμ_comp x.val
    rw [hcomp]
    exact hθ_cont.comp continuous_subtypeVal
  refine ⟨μ, ⟨hμ_cont, hμ_comp⟩, fun μ' ⟨_, hμ'⟩ ↦ ?_⟩
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj g
  exact (DFunLike.congr_fun hμ' a).trans (DFunLike.congr_fun hμ_comp a).symm

end TauCeti.ClassFieldTheory

namespace ContinuousMonoidHom

open TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {C : Type*} [Group C] [TopologicalSpace C]
  [T1Space C] (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* C)
  (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1)

/-- **Factorization through the Artin map.** The continuous homomorphism `G_K^ab → C` whose
composite with the global Artin map `finiteIdeleArtinMap K` is a given continuous homomorphism
`θ : 𝔸_{K,f}^× → C` that is trivial on `K^×`. -/
def finiteIdeleArtinLift : Field.absoluteGaloisGroupAbelianization K →ₜ* C :=
  let h := (existsUnique_continuous_comp_finiteIdeleArtinMap_eq θ.toMonoidHom θ.continuous_toFun
    hθ).exists
  ⟨h.choose, h.choose_spec.1⟩

/-- The factorization of `θ` through the Artin map takes the value `θ a` at the global Artin symbol
of a finite idele `a`. -/
@[simp]
theorem finiteIdeleArtinLift_finiteIdeleArtinMap (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    θ.finiteIdeleArtinLift hθ (finiteIdeleArtinMap K a) = θ a :=
  DFunLike.congr_fun (existsUnique_continuous_comp_finiteIdeleArtinMap_eq θ.toMonoidHom
    θ.continuous_toFun hθ).exists.choose_spec.2 a

/-- **The factorization on full ideles.** The absolute global Artin symbol is in the arithmetic
normalization, hence the inverse. The infinite components of the idele `y` do not contribute. -/
@[simp]
theorem finiteIdeleArtinLift_absoluteGlobalArtinMap (y : IdeleGroup (𝓞 K) K) :
    θ.finiteIdeleArtinLift hθ (absoluteGlobalArtinMap K y) =
      (θ (IdeleGroup.toFiniteIdele (𝓞 K) K y))⁻¹ := by
  obtain ⟨z, d, a, hd, hdf, rfl⟩ :=
    IdeleGroup.exists_mem_connectedComponentOfOne_and_unitEmbedding_mul_mul_ofFiniteIdele_eq y
  -- The principal factor and the identity-component factor have trivial Artin symbol.
  have hz : (IdeleGroup.unitEmbedding (𝓞 K) K z : IdeleClassGroup (𝓞 K) K) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
  have hd' : absoluteGlobalArtinMap K (d : IdeleClassGroup (𝓞 K) K) = 1 :=
    absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent K <|
      Subgroup.map_connectedComponentOfOne_le (f := QuotientGroup.mk' _)
        QuotientGroup.continuous_mk ⟨d, hd, rfl⟩
  have ha := θ.finiteIdeleArtinLift_finiteIdeleArtinMap hθ a
  rw [finiteIdeleArtinMap_apply, map_inv, inv_eq_iff_eq_inv] at ha
  simp [hz, hd', hdf, hθ, ha]

variable {θ} in
/-- The factorization through the Artin map is unique. No continuity is needed, since the Artin map
is surjective on finite ideles. -/
theorem eq_finiteIdeleArtinLift {μ : Field.absoluteGaloisGroupAbelianization K →ₜ* C}
    (h : ∀ a, μ (finiteIdeleArtinMap K a) = θ a) : μ = θ.finiteIdeleArtinLift hθ :=
  ContinuousMonoidHom.ext <| (surjective_finiteIdeleArtinMap K).forall.2 fun a ↦ by simp [h]

end ContinuousMonoidHom
