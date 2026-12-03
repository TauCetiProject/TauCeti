/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.Topology.Instances.Matrix
-- Non-public: used only inside proofs.
import Mathlib.GroupTheory.Subgroup.Simple
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Semisimple.Restriction
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Gluing Galois representations from open normal subgroups along most Frobenii

Let `F` be a number field, `G_F = Field.absoluteGaloisGroup F` with the Krull topology, and `K` a
Hausdorff topological field (of arbitrary characteristic). Suppose we are given a continuous
semisimple representation `ρ₀ : N₀ →* GL n K` on an open normal subgroup `N₀ ≤ G_F` and a family
`ρ t : N t →* GL n K` of continuous semisimple representations on open normal subgroups
`N t ≤ G_F`, all satisfying fiberwise characteristic-polynomial approximation by a common
polynomial family `P : FrobeniusDatum F → K[X]` along `mostFrobenii F`.

Suppose further that a set `I ⊆ G_F` meets every coset of `N₀` inside every subgroup containing it
(`I ⊆ H → N₀ ⊔ H = ⊤`), that every conjugate of an element of `I` lies in `ker (ρ t)` for every `t`,
and that every Frobenius datum `y : FrobeniusDatum F` has `y.frob ∈ N t` for some `t`. Then `ρ₀`
extends to a continuous semisimple representation `R : G_F →* GL n K` that is conjugate to `ρ t` on
each `N t` and satisfies characteristic-polynomial approximation by `P` along `mostFrobenii F`
(`TauCeti.GaloisRep.exists_glued_of_open_subgroups`).

The proof proceeds in three modular steps:
1. `TauCeti.GaloisRep.existsUnique_extend_of_sup_eq_top`: a group homomorphism `ρ₀ : N₀ →* M` that
   vanishes on `N₀ ⊓ K` for a normal subgroup `K` with `N₀ ⊔ K = ⊤` extends uniquely to a
   homomorphism `R : G →* M` killing `K`.
2. `TauCeti.GaloisRep.exists_conj_on_inf_of_mostFrobenii_approx`: two continuous semisimple
   representations on open normal subgroups of `G_F` sharing characteristic-polynomial approximation
   along `mostFrobenii F` have equal characteristic polynomials on the intersection (by
   `TauCeti.GaloisRep.charpoly_eq_of_mostFrobeniiAt_approx`) and are therefore conjugate there by
   Clifford's theorem (`Representation.isSemisimpleRepresentation_comp_subtype`) and Brauer–Nesbitt
   (`Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation`).
3. `TauCeti.GaloisRep.eventually_mostFrobenii_approx_of_locally_conj`: local conjugacy on a
   covering family of open subgroups transfers fiberwise characteristic-polynomial approximation
   along `mostFrobenii F` via Chebotarev existence (`IsOpen.exists_frobeniusDatum_mem`).

## Main results

* `TauCeti.GaloisRep.existsUnique_extend_of_sup_eq_top`: unique extension of a homomorphism across
  a normal subgroup `K` with `N₀ ⊔ K = ⊤` and `N₀ ⊓ K ≤ ker ρ₀`.
* `TauCeti.GaloisRep.isSemisimpleRepresentation_ofGL_iff_comp_subtype`: a representation killing a
  normal subgroup `K` with `N₀ ⊔ K = ⊤` is semisimple iff its restriction to `N₀` is semisimple.
* `TauCeti.GaloisRep.exists_conj_on_inf_of_mostFrobenii_approx`: conjugacy on `N₀ ⊓ N₁` of two
  continuous semisimple representations on open normal subgroups sharing characteristic-polynomial
  approximation along `mostFrobenii F`.
* `TauCeti.GaloisRep.eventually_mostFrobenii_approx_of_locally_conj`: transfer of characteristic-
  polynomial approximation along `mostFrobenii F` from a locally conjugate open-subgroup family.
* `TauCeti.GaloisRep.exists_glued_of_open_subgroups`: gluing continuous semisimple representations
  from open normal subgroups to `Field.absoluteGaloisGroup F`.

## Provenance

Adapted and generalized (from `PadicAlgCl ℓ` with `IsTraceNondeg` and `ℕ`-indexed subgroups to
arbitrary Hausdorff topological fields of arbitrary characteristic, native Mathlib
`Representation.IsSemisimpleRepresentation`, and arbitrary index types `ι`) from
`New.GaloisRep.exists_monoidHom_eq_of_mul_mem`, `New.GaloisRep.Attached.exists_conj_on_inf`,
`New.GaloisRep.attached_of_locally_conj`, and `New.GaloisRep.exists_attached_of_open_subgroups` in
`grh/src/Lib/GaloisRep/Main/OddRank.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField
open scoped Polynomial Pointwise

namespace TauCeti.GaloisRep

section Extension

/-- If `N₀` and a normal subgroup `K` of `G` satisfy `N₀ ⊔ K = ⊤`, then any group homomorphism
`ρ₀ : N₀ →* M` vanishing on `N₀ ⊓ K` extends uniquely to a homomorphism `R : G →* M` with
`R.comp N₀.subtype = ρ₀` and `K ≤ R.ker`. -/
theorem existsUnique_extend_of_sup_eq_top {G M : Type*} [Group G] [Group M]
    {N₀ K : Subgroup G} [K.Normal] (ρ₀ : N₀ →* M) (h_sup : N₀ ⊔ K = ⊤)
    (h_ker : ∀ y : N₀, (y : G) ∈ K → ρ₀ y = 1) :
    ∃! R : G →* M, R.comp N₀.subtype = ρ₀ ∧ K ≤ R.ker := by
  have h_mem (g : G) : ∃ x ∈ N₀, ∃ k ∈ K, x * k = g :=
    Set.mem_mul.mp ((Subgroup.mul_normal N₀ K).symm ▸ h_sup.symm ▸ Subgroup.mem_top g)
  choose x hx k hk hxk using h_mem
  have hmk (g : G) : (QuotientGroup.mk (x g) : G ⧸ K) = QuotientGroup.mk g := by
    nth_rw 2 [← hxk g]
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (hk g), mul_one]
  have h_eq {a b : N₀} (h : (a : G)⁻¹ * b ∈ K) : ρ₀ a = ρ₀ b :=
    (ρ₀.eq_iff.mpr (h_ker (a⁻¹ * b) h)).symm
  refine ⟨MonoidHom.mk' (fun g ↦ ρ₀ ⟨x g, hx g⟩) fun a b ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← ρ₀.map_mul]
    refine h_eq (QuotientGroup.eq.mp ?_)
    rw [hmk (a * b), QuotientGroup.mk_mul, ← hmk a, ← hmk b, Subgroup.coe_mul,
      QuotientGroup.mk_mul]
  · ext a
    exact h_eq (QuotientGroup.eq.mp (hmk a))
  · intro g hg
    refine h_ker ⟨x g, hx g⟩ ?_
    simp only [eq_mul_inv_of_mul_eq (hxk g)]
    exact K.mul_mem hg (K.inv_mem (hk g))
  · rintro R' ⟨hR'_comp, hR'_ker⟩
    ext g
    nth_rw 1 [← hxk g]
    rw [R'.map_mul, MonoidHom.mem_ker.mp (hR'_ker (hk g)), mul_one]
    exact DFunLike.congr_fun hR'_comp ⟨x g, hx g⟩

/-- If `N₀ ⊔ K = ⊤` with `K` normal and `R : G →* GL n A` kills `K`, then `Representation.ofGL R`
is semisimple if and only if its restriction to `N₀` is semisimple. -/
theorem isSemisimpleRepresentation_ofGL_iff_comp_subtype {G A n : Type*} [Group G] [Field A]
    [Fintype n] [DecidableEq n] {N₀ K : Subgroup G} [K.Normal] (R : G →* GL n A)
    (h_sup : N₀ ⊔ K = ⊤) (h_ker : K ≤ R.ker) :
    (Representation.ofGL R).IsSemisimpleRepresentation ↔
      (Representation.ofGL (R.comp N₀.subtype)).IsSemisimpleRepresentation := by
  let Rbar : (G ⧸ K) →* GL n A := QuotientGroup.lift K R h_ker
  have h_surj : Function.Surjective ((QuotientGroup.mk' K).comp N₀.subtype) := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ (N₀ : Set G) * (K : Set G) := by
      rw [← Subgroup.mul_normal, h_sup]; exact Subgroup.mem_top g
    obtain ⟨x, hx, k, hk, hxk⟩ := Set.mem_mul.mp hg
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply]
    rw [← hxk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hk, mul_one]
  have h_eq : (Representation.ofGL Rbar).comp (QuotientGroup.mk' K) = Representation.ofGL R := by
    ext g v i; simp [Rbar]
  have h_eq₀ : (Representation.ofGL Rbar).comp ((QuotientGroup.mk' K).comp N₀.subtype) =
      Representation.ofGL (R.comp N₀.subtype) := by
    ext x v i; simp [Rbar]
  rw [← h_eq, ← h_eq₀,
    MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _ (QuotientGroup.mk'_surjective K),
    MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _ h_surj]

end Extension

section Gluing

variable {F : Type*} [Field F] [NumberField F]

/-- Two continuous semisimple representations on open normal subgroups `N₀, N₁ ≤ G_F` over a
Hausdorff topological field `K` that share characteristic-polynomial approximation by `P` along
`mostFrobenii F` are conjugate on `N₀ ⊓ N₁`. -/
theorem exists_conj_on_inf_of_mostFrobenii_approx {K n : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [Fintype n] [DecidableEq n]
    {P : FrobeniusDatum F → K[X]}
    {N₀ N₁ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal] [N₁.Normal]
    (hN₀ : IsOpen (N₀ : Set (Field.absoluteGaloisGroup F)))
    (hN₁ : IsOpen (N₁ : Set (Field.absoluteGaloisGroup F)))
    {ρ₀ : N₀ →* GL n K} {ρ₁ : N₁ →* GL n K}
    (hρ₀_cont : Continuous ρ₀) (hρ₁_cont : Continuous ρ₁)
    [hρ₀_ss : (Representation.ofGL ρ₀).IsSemisimpleRepresentation]
    [hρ₁_ss : (Representation.ofGL ρ₁).IsSemisimpleRepresentation]
    (hρ₀_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N₀, (z : Field.absoluteGaloisGroup F) = y.frob →
        ((ρ₀ z).val.charpoly - P y).coeff i ∈ U)
    (hρ₁_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N₁, (z : Field.absoluteGaloisGroup F) = y.frob →
        ((ρ₁ z).val.charpoly - P y).coeff i ∈ U) :
    ∃ Q : GL n K, ∀ g : ↥(N₀ ⊓ N₁),
      ρ₀ (Subgroup.inclusion inf_le_left g) = Q * ρ₁ (Subgroup.inclusion inf_le_right g) * Q⁻¹ := by
  let ι₀ : ↥(N₀ ⊓ N₁) →* N₀ := Subgroup.inclusion inf_le_left
  let ι₁ : ↥(N₀ ⊓ N₁) →* N₁ := Subgroup.inclusion inf_le_right
  have h_ss {M : Subgroup (Field.absoluteGaloisGroup F)} (hM : N₀ ⊓ N₁ ≤ M)
      (ρ : M →* GL n K) [hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation] :
      (Representation.ofGL (ρ.comp (Subgroup.inclusion hM))).IsSemisimpleRepresentation := by
    let S : Subgroup M := (N₀ ⊓ N₁).subgroupOf M
    have : S.Normal := Subgroup.normal_subgroupOf
    have e : Representation.ofGL (ρ.comp (Subgroup.inclusion hM)) =
        ((Representation.ofGL ρ).comp S.subtype).comp
          (Subgroup.subgroupOfEquivOfLe hM).symm.toMonoidHom :=
      MonoidHom.ext fun g ↦ by simp [Representation.ofGL_apply]; rfl
    exact e ▸ (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      (Subgroup.subgroupOfEquivOfLe hM).symm.surjective _).mpr
      (Representation.isSemisimpleRepresentation_comp_subtype (Representation.ofGL ρ) S)
  have h_ss₀ := h_ss inf_le_left ρ₀; have h_ss₁ := h_ss inf_le_right ρ₁
  have h_cp (g : ↥(N₀ ⊓ N₁)) :
      (Representation.ofGL (ρ₀.comp ι₀) g).charpoly =
        (Representation.ofGL (ρ₁.comp ι₁) g).charpoly := by
    have hlin (M : Matrix n n K) : Matrix.toLin' M = M.mulVecLin := rfl
    rw [Representation.ofGL_apply, Representation.ofGL_apply, MonoidHom.comp_apply,
      MonoidHom.comp_apply, hlin, hlin, Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin]
    exact charpoly_eq_of_mostFrobeniiAt_approx
      (fun s hs ↦ hN₀.isOpenMap_subtypeVal.image_mem_nhds hs)
      (fun s hs ↦ hN₁.isOpenMap_subtypeVal.image_mem_nhds hs)
      (continuous_iff_continuousAt.mp (Units.continuous_val.comp hρ₀_cont) _)
      (continuous_iff_continuousAt.mp (Units.continuous_val.comp hρ₁_cont) _)
      (fun i U hU ↦ (hρ₀_approx i U hU).filter_mono (mostFrobeniiAt_le_mostFrobenii _))
      (fun i U hU ↦ (hρ₁_approx i U hU).filter_mono (mostFrobeniiAt_le_mostFrobenii _)) rfl
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
    (Representation.ofGL (ρ₀.comp ι₀)) (Representation.ofGL (ρ₁.comp ι₁)) h_cp
  let Q : GL n K := ⟨LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap,
    LinearMap.toMatrix' e.toLinearEquiv.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
         LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
         LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]⟩
  refine ⟨Q, fun g ↦ Units.ext (Matrix.toLinAlgEquiv'.injective (LinearMap.ext fun v ↦ ?_))⟩
  have hQ_val (w) : Q.val.mulVec w = e.symm w :=
    congrArg (· w) (LinearMap.mulVecLin_toMatrix' e.toLinearEquiv.symm.toLinearMap)
  have hQ_inv (w) : (↑Q⁻¹ : Matrix n n K).mulVec w = e w :=
    congrArg (· w) (LinearMap.mulVecLin_toMatrix' e.toLinearEquiv.toLinearMap)
  simp only [Units.val_mul, map_mul, mul_apply_eq_comp, Matrix.toLinAlgEquiv'_apply, hQ_inv, hQ_val]
  simpa [Representation.ofGL_apply, ι₀, ι₁] using
    congrArg e.symm (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v)

/-- If `R : G_F →* GL n K` is conjugate on each open subgroup `N t` to a representation `ρ t`
satisfying fiberwise approximation by `P` at coefficient index `i` along `mostFrobenii F`, and
every Frobenius datum `y` has `y.frob ∈ N t` for some `t`, then `R` satisfies approximation by `P`
at index `i` along `mostFrobenii F`. -/
theorem eventually_mostFrobenii_approx_of_locally_conj {K n ι : Type*} [CommRing K]
    [TopologicalSpace K] [Fintype n] [DecidableEq n]
    {P : FrobeniusDatum F → K[X]} (i : ℕ)
    {N : ι → Subgroup (Field.absoluteGaloisGroup F)}
    (hN_open : ∀ t : ι, IsOpen (N t : Set (Field.absoluteGaloisGroup F)))
    {ρ : ∀ t : ι, N t →* GL n K}
    (hρ_approx : ∀ t : ι, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N t, (z : Field.absoluteGaloisGroup F) = y.frob →
        ((ρ t z).val.charpoly - P y).coeff i ∈ U)
    {R : Field.absoluteGaloisGroup F →* GL n K} (Q : ι → GL n K)
    (hR_conj : ∀ (t : ι) (g : N t), R g = Q t * ρ t g * (Q t)⁻¹)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ t : ι, y.frob ∈ N t) :
    ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ((R y.frob).val.charpoly - P y).coeff i ∈ U := by
  intro U hU
  rw [Filter.eventually_iff, mem_mostFrobenii_iff]
  intro V hV hV_ne
  obtain ⟨y₀, -, hy₀_mem⟩ :=
    hV.exists_frobeniusDatum_mem hV_ne (Filter.Eventually.of_forall fun _ ↦ trivial)
  obtain ⟨t, hy₀_N⟩ := h_frob y₀
  have h_open_inter : IsOpen (V ∩ (N t : Set (Field.absoluteGaloisGroup F))) := hV.inter (hN_open t)
  have h_ne_inter : (V ∩ (N t : Set (Field.absoluteGaloisGroup F))).Nonempty :=
    ⟨y₀.frob, hy₀_mem, hy₀_N⟩
  obtain ⟨O, hO_sub, hO_open, hO_ne, h_ev⟩ :=
    (mem_mostFrobenii_iff.mp (Filter.eventually_iff.mp (hρ_approx t U hU)))
      _ h_open_inter h_ne_inter
  refine ⟨O, hO_sub.trans Set.inter_subset_left, hO_open, hO_ne, ?_⟩
  filter_upwards [h_ev] with w hw y hyw hyO
  have hyN : y.frob ∈ N t := (hO_sub hyO).right
  have h_cp : (R y.frob).val.charpoly = (ρ t ⟨y.frob, hyN⟩).val.charpoly := by
    rw [hR_conj t ⟨y.frob, hyN⟩, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj]
  rw [h_cp]
  exact hw y hyw hyO ⟨y.frob, hyN⟩ rfl

/-- **Gluing continuous semisimple Galois representations from open normal subgroups.**
Let `ρ₀` on an open normal subgroup `N₀ ≤ G_F` and `ρ t` (`t : ι`) on open normal
subgroups `N t ≤ G_F` be continuous semisimple representations into `GL n K` over a Hausdorff
topological field `K` (of arbitrary characteristic), all satisfying fiberwise
characteristic-polynomial approximation by `P` along `mostFrobenii F`. Suppose `I ⊆ G_F` generates
coset representatives of `N₀` inside every subgroup containing it (`I ⊆ H → N₀ ⊔ H = ⊤`), every
conjugate of an element of `I` lies in `ker (ρ t)` for all `t`, and every Frobenius datum has its
Frobenius element in some `N t`. Then `ρ₀` extends to a continuous semisimple representation
`R : G_F →* GL n K` conjugate to `ρ t` on each `N t` and satisfying characteristic-polynomial
approximation by `P` along `mostFrobenii F`. -/
theorem exists_glued_of_open_subgroups {K n ι : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [Fintype n] [DecidableEq n]
    {P : FrobeniusDatum F → K[X]}
    {N₀ : Subgroup (Field.absoluteGaloisGroup F)} [N₀.Normal]
    (hN₀_open : IsOpen (N₀ : Set (Field.absoluteGaloisGroup F)))
    {ρ₀ : N₀ →* GL n K} (hρ₀_cont : Continuous ρ₀)
    [hρ₀_ss : (Representation.ofGL ρ₀).IsSemisimpleRepresentation]
    (hρ₀_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N₀, (z : Field.absoluteGaloisGroup F) = y.frob →
        ((ρ₀ z).val.charpoly - P y).coeff i ∈ U)
    {N : ι → Subgroup (Field.absoluteGaloisGroup F)} [∀ t : ι, (N t).Normal]
    (hN_open : ∀ t : ι, IsOpen (N t : Set (Field.absoluteGaloisGroup F)))
    {ρ : ∀ t : ι, N t →* GL n K} (hρ_cont : ∀ t : ι, Continuous (ρ t))
    [hρ_ss : ∀ t : ι, (Representation.ofGL (ρ t)).IsSemisimpleRepresentation]
    (hρ_approx : ∀ t : ι, ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : N t, (z : Field.absoluteGaloisGroup F) = y.frob →
        ((ρ t z).val.charpoly - P y).coeff i ∈ U)
    {I : Set (Field.absoluteGaloisGroup F)}
    (h_gen : ∀ H : Subgroup (Field.absoluteGaloisGroup F), I ⊆ (H : Set _) → N₀ ⊔ H = ⊤)
    (h_kill : ∀ s ∈ I, ∀ (c : Field.absoluteGaloisGroup F) (t : ι),
      ∃ h_mem : c * s * c⁻¹ ∈ N t, ρ t ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ y : FrobeniusDatum F, ∃ t : ι, y.frob ∈ N t) :
    ∃ R : Field.absoluteGaloisGroup F →* GL n K,
      Continuous R ∧ (Representation.ofGL R).IsSemisimpleRepresentation ∧
      R.comp N₀.subtype = ρ₀ ∧
      (∀ t : ι, ∃ Q : GL n K, ∀ g : N t, R g = Q * ρ t g * Q⁻¹) ∧
      ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
        ((R y.frob).val.charpoly - P y).coeff i ∈ U := by
  let L : Subgroup (Field.absoluteGaloisGroup F) :=
    (⨅ t : ι, (ρ t).ker.map (N t).subtype).normalCore
  choose Q hQ using fun t ↦ exists_conj_on_inf_of_mostFrobenii_approx hN₀_open (hN_open t)
    hρ₀_cont (hρ_cont t) hρ₀_approx (hρ_approx t)
  have h_conj (t : ι) (g : N t) (y : Field.absoluteGaloisGroup F) (hy : y ∈ L)
      (hgy : (g : Field.absoluteGaloisGroup F) * y ∈ N₀) :
      ρ₀ ⟨(g : Field.absoluteGaloisGroup F) * y, hgy⟩ = Q t * ρ t g * (Q t)⁻¹ := by
    obtain ⟨y', hy'_ker, rfl⟩ := Subgroup.mem_iInf.mp (Subgroup.normalCore_le _ hy) t
    have h_mul : ρ t g = ρ t (g * y') := by
      rw [(ρ t).map_mul, MonoidHom.mem_ker.mp hy'_ker, mul_one]
    exact h_mul ▸ hQ t ⟨(g : Field.absoluteGaloisGroup F) * y', hgy, (g * y').prop⟩
  have h_sup : N₀ ⊔ L = ⊤ := h_gen L fun s hs c ↦
    Subgroup.mem_iInf.mpr fun t ↦ let ⟨hm, h1⟩ := h_kill s hs c t; ⟨⟨c * s * c⁻¹, hm⟩, h1, rfl⟩
  have h_decomp (g : Field.absoluteGaloisGroup F) : ∃ x ∈ N₀, ∃ k ∈ L, x * k = g :=
    Set.mem_mul.mp ((Subgroup.mul_normal N₀ L).symm ▸ h_sup.symm ▸ Subgroup.mem_top g)
  have h_ker (y : N₀) (hy : (y : Field.absoluteGaloisGroup F) ∈ L) : ρ₀ y = 1 := by
    obtain ⟨y₀, -, -⟩ := isOpen_univ.exists_frobeniusDatum_mem (F := F) Set.univ_nonempty
      (Eventually.of_forall fun _ ↦ trivial)
    obtain ⟨t₀, -⟩ := h_frob y₀
    simpa [Subtype.ext (one_mul (y : Field.absoluteGaloisGroup F))] using
      h_conj t₀ 1 y hy (by simp [y.prop])
  obtain ⟨R, ⟨hR_comp, hR_ker⟩, -⟩ := existsUnique_extend_of_sup_eq_top ρ₀ h_sup h_ker
  have hR_cont : Continuous R :=
    continuous_of_continuousAt_one R fun W hW ↦ hN₀_open.isOpenMap_subtypeVal.nhds_le 1
      ((hρ₀_cont.congr (DFunLike.congr_fun hR_comp.symm)).tendsto 1 hW)
  have hR_ss : (Representation.ofGL R).IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_ofGL_iff_comp_subtype R h_sup hR_ker).mpr (hR_comp.symm ▸ hρ₀_ss)
  have hR_conj (t : ι) (g : N t) : R g = Q t * ρ t g * (Q t)⁻¹ := by
    obtain ⟨x, hx, k, hk, hxk⟩ := h_decomp g
    have hg_inv : (g : Field.absoluteGaloisGroup F) * k⁻¹ ∈ N₀ := by
      rw [← hxk, mul_inv_cancel_right]; exact hx
    have hR_eq : R g = ρ₀ ⟨(g : Field.absoluteGaloisGroup F) * k⁻¹, hg_inv⟩ := by
      rw [← DFunLike.congr_fun hR_comp, MonoidHom.comp_apply, Subgroup.coe_subtype, R.map_mul,
        MonoidHom.mem_ker.mp (hR_ker (L.inv_mem hk)), mul_one]
    exact hR_eq.trans (h_conj t g k⁻¹ (L.inv_mem hk) hg_inv)
  exact ⟨R, hR_cont, hR_ss, hR_comp, fun t ↦ ⟨Q t, hR_conj t⟩, fun i ↦
    eventually_mostFrobenii_approx_of_locally_conj i hN_open (fun t ↦ hρ_approx t i)
      Q hR_conj h_frob⟩

end Gluing

end TauCeti.GaloisRep
