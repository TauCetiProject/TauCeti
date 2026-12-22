/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The index of a frame lattice in its preimage under `1 - 2 β z`

Let `K` be a number field, `g ∈ GL_n(𝔸_f)` and `Λ = Kⁿ ∩ g Ôⁿ` its frame lattice
(`Matrix.GeneralLinearGroup.frameLattice`). If `z ∈ M_n(K)` is integral in the frame `g` and
`β ∈ 𝓞_K`, then `B = 1 - 2 β z` maps `Λ` into itself; on `Λ` it is `1 - 2 A` with `A` integral, so
its determinant over `ℤ` is odd, hence nonzero, and `Λ` has index `|N_{K/ℚ}(det B)|` in `B⁻¹ Λ`.

The index is computed for any finitely generated subgroup `L` spanning a `ℚ`-vector space `V`
and any `f` preserving `L`: a `ℤ`-basis of `L` is a `ℚ`-basis of `V`, so the determinant of `f`
on `L` over `ℤ` is its determinant over `ℚ`, and `[f⁻¹ L : L] = [L : f L]` is the absolute value
of that determinant (`Submodule.natAbs_det_equiv`). Over `Kⁿ` the determinant over `ℚ` of a
`K`-linear map is the norm of its determinant over `K` (`LinearMap.det_restrictScalars`).

## Main results

* `Submodule.intCast_det_restrict`: the determinant on a spanning lattice over `ℤ` is the
  determinant over `ℚ`.
* `Submodule.relIndex_comap_eq_natAbs_det`: a spanning lattice has index `|det f|` in `f⁻¹ L`.
* `Matrix.GeneralLinearGroup.span_rat_frameLattice_eq_top`: `Kⁿ ∩ g Ôⁿ` spans `Kⁿ` over `ℚ`.
* `Matrix.GeneralLinearGroup.relIndex_comap_one_sub_two_smul`: `B = 1 - 2 β z` preserves
  `Kⁿ ∩ g Ôⁿ`, `det B ≠ 0`, and the index of the lattice in its preimage is `|N_{K/ℚ}(det B)|`.

## Provenance

Adapted from `New.Variety.relIndex_comap_one_sub_two_smul` and the private lemmas before it
(`det_realVecAction`, `det_ne_zero_of_eq_one_add_neg_two_smul`,
`realVecAction_one_sub_two_smul_mem_and_det_ne_zero`) in `src/Lib/Shimura/Transfer/Lefschetz.lean`
of leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The source computes the index on the real points `(K ⊗ ℝ)ⁿ` through real determinants and the
product of the `σ (det B)` over the complex embeddings of a CM field; here the index is computed
in `Kⁿ` over `ℚ`, for any number field, as the absolute value of the norm.
-/

public section

noncomputable section

open Module

namespace Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Determinants on a lattice.** Let `L` be a finitely generated subgroup of a `ℚ`-vector space
`V` spanning `V`, and `f` a `ℚ`-linear endomorphism of `V` preserving `L`. Then the determinant of
`f` on `L` over `ℤ` is the determinant of `f` over `ℚ`. -/
theorem intCast_det_restrict {L : Submodule ℤ V} [Module.Finite ℤ L]
    (hL : span ℚ (L : Set V) = ⊤) {f : V →ₗ[ℚ] V} (hf : ∀ y ∈ L, f y ∈ L) :
    ((LinearMap.det ((f.restrictScalars ℤ).restrict hf) : ℤ) : ℚ) = LinearMap.det f := by
  have := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ V
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L
  have hli : LinearIndependent ℚ fun i ↦ (b i : V) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (b.linearIndependent.map' L.subtype L.ker_subtype)
  have hsp : ⊤ ≤ span ℚ (Set.range fun i ↦ (b i : V)) := by
    rw [← hL, span_le]
    intro y hy
    have h := mem_map_of_mem (f := L.subtype) (b.span_eq ▸ mem_top : (⟨y, hy⟩ : L) ∈ span ℤ _)
    rw [map_span, ← Set.range_comp] at h
    exact span_le_restrictScalars ℤ ℚ _ h
  let b' := Basis.mk hli hsp
  have hrepr : (b'.repr.toLinearMap.restrictScalars ℤ) ∘ₗ L.subtype =
      Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ) ∘ₗ b.repr.toLinearMap :=
    b.ext fun j ↦ by
      have hj : (b j : V) = b' j := (Basis.mk_apply hli hsp j).symm
      simp [hj]
  have key (i : _) (x : L) : b'.repr (x : V) i = (b.repr x i : ℚ) := by
    simpa using congrArg (fun F ↦ F x i) hrepr
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b']
  change Int.castRingHom ℚ _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, Int.coe_castRingHom, ← key, Basis.mk_apply]
  rfl

/-- **The index of a lattice in its preimage.** Let `L` be a finitely generated subgroup of a
`ℚ`-vector space `V` spanning `V`, and `f` a `ℚ`-linear endomorphism of `V` with nonzero
determinant preserving `L`. Then `L` has index `|det f|` in `f⁻¹ L`, with the determinant taken
on `L` over `ℤ`. -/
theorem relIndex_comap_eq_natAbs_det {L : Submodule ℤ V} [Module.Finite ℤ L]
    (hL : span ℚ (L : Set V) = ⊤) {f : V →ₗ[ℚ] V} (hf : ∀ y ∈ L, f y ∈ L)
    (hdet : LinearMap.det f ≠ 0) :
    L.toAddSubgroup.relIndex (L.comap (f.restrictScalars ℤ)).toAddSubgroup =
      (LinearMap.det ((f.restrictScalars ℤ).restrict hf)).natAbs := by
  have := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ V
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := L)).mp inferInstance
  have : FiniteDimensional ℚ V :=
    ⟨by rw [← hL, ← hs, span_span_of_tower]; exact ⟨s, rfl⟩⟩
  let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  have he (y : V) : e y = f y := LinearMap.equivOfIsUnitDet_apply _ y
  have hinj : Function.Injective f := fun a b h ↦ e.injective (by rw [he, he, h])
  have hsurj : Function.Surjective f := fun y ↦ ⟨e.symm y, by rw [← he, e.apply_symm_apply]⟩
  set g := (f.restrictScalars ℤ).restrict hf
  have hginj : Function.Injective g := fun a b h ↦
    Subtype.ext (hinj (congrArg Subtype.val h))
  have hcomap : (L.comap (f.restrictScalars ℤ)).toAddSubgroup =
      L.toAddSubgroup.comap (f.toAddMonoidHom) := rfl
  rw [hcomap, ← AddSubgroup.relIndex_map_map_of_injective _ _ (f := f.toAddMonoidHom) hinj,
    AddSubgroup.map_comap_eq_self_of_surjective (f := f.toAddMonoidHom) hsurj]
  have hsub : (L.toAddSubgroup.map f.toAddMonoidHom).addSubgroupOf L.toAddSubgroup =
      (LinearMap.range g).toAddSubgroup := by
    ext ⟨y, hy⟩
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map, mem_toAddSubgroup,
      LinearMap.toAddMonoidHom_coe, LinearMap.mem_range, Subtype.ext_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ ↦ ⟨x, x.property, hxy⟩⟩
  rw [AddSubgroup.relIndex, hsub]
  calc (LinearMap.range g).toAddSubgroup.index = Nat.card (L ⧸ LinearMap.range g) := rfl
    _ = _ := (natAbs_det_equiv (LinearMap.range g) (LinearEquiv.ofInjective g hginj)).symm
    _ = _ := by congr 2

end Submodule

namespace Matrix.GeneralLinearGroup

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

variable {K : Type*} [Field K] [NumberField K] {n : Type*} [Fintype n] [DecidableEq n]

/-- `Kⁿ ∩ g Ôⁿ` spans `Kⁿ` over `ℚ`: its `ℚ`-span is stable under `K`, as every element of `K`
is an integer of `K` divided by a nonzero integer. -/
theorem span_rat_frameLattice_eq_top (g : GL n (FiniteAdeleRing (𝓞 K) K)) :
    Submodule.span ℚ (g.frameLattice : Set (n → K)) = ⊤ := by
  set S := Submodule.span ℚ (g.frameLattice : Set (n → K))
  have : Algebra.IsAlgebraic ℤ K := .trans ℤ ℚ K
  have hsmul (k : K) {v : n → K} (hv : v ∈ S) : k • v ∈ S := by
    obtain ⟨m, hm, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) k).exists_integral_multiple
    let o : 𝓞 K := ⟨m • k, hint⟩
    have hk : k = (m : ℚ)⁻¹ • (o : K) := by
      change k = (m : ℚ)⁻¹ • (m • k)
      rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.mpr hm)]
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rw [hk, smul_assoc, algebraMap_smul]
      exact S.smul_mem _ (Submodule.subset_span (g.frameLattice.smul_mem o hx))
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | smul q x _ hx => rw [smul_comm]; exact S.smul_mem q hx
  let S' : Submodule K (n → K) := { S.toAddSubmonoid with smul_mem' := fun k _ hv ↦ hsmul k hv }
  have hle : Submodule.span K (g.frameLattice : Set (n → K)) ≤ S' :=
    Submodule.span_le.mpr Submodule.subset_span
  exact eq_top_iff.mpr fun v _ ↦ hle (g.span_frameLattice_eq_top ▸ Submodule.mem_top)

/-- **The index of a frame lattice in its preimage under `1 - 2 β z`.** If `z ∈ M_n(K)` is
integral in the frame `g` (`g⁻¹ z g` has integral entries) and `β` is an integer of `K`, then
`B = 1 - 2 β z` maps `Λ = Kⁿ ∩ g Ôⁿ` into itself, `det B ≠ 0`, and `Λ` has index
`|N_{K/ℚ}(det B)|` in `B⁻¹ Λ`. -/
theorem relIndex_comap_one_sub_two_smul {g : GL n (FiniteAdeleRing (𝓞 K) K)}
    {z : Matrix n n K}
    (hz : ∀ i j, ((↑g⁻¹ : Matrix n n (FiniteAdeleRing (𝓞 K) K)) *
      z.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) *
        (↑g : Matrix n n (FiniteAdeleRing (𝓞 K) K))) i j ∈ integralAdeles (𝓞 K) K)
    (β : 𝓞 K) :
    (∀ y ∈ g.frameLattice, (1 - ((2 * β : 𝓞 K) : K) • z) *ᵥ y ∈ g.frameLattice) ∧
      (1 - ((2 * β : 𝓞 K) : K) • z).det ≠ 0 ∧
      ((g.frameLattice.toAddSubgroup.relIndex (g.frameLattice.toAddSubgroup.comap
        (1 - ((2 * β : 𝓞 K) : K) • z).mulVecLin.toAddMonoidHom) : ℕ) : ℚ) =
        |Algebra.norm ℚ (1 - ((2 * β : 𝓞 K) : K) • z).det| := by
  set B := 1 - ((2 * β : 𝓞 K) : K) • z
  set L := g.frameLattice.restrictScalars ℤ
  have : Module.Finite ℤ L := Module.Finite.iff_fg.mpr g.fg_frameLattice.restrictScalars
  have hzL {y : n → K} (hy : y ∈ g.frameLattice) : (((β : 𝓞 K) : K) • z) *ᵥ y ∈ g.frameLattice := by
    rw [smul_mulVec, algebraMap_smul]
    exact g.frameLattice.smul_mem β (mulVec_mem_frameLattice hz hy)
  have hBy (y : n → K) : B *ᵥ y = y + (-2 : ℤ) • ((((β : 𝓞 K) : K) • z) *ᵥ y) := by
    have h2 : ((2 * β : 𝓞 K) : K) = 2 * (β : K) := by simp [map_ofNat]
    rw [sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, h2]
    module
  have hBL (y : n → K) (hy : y ∈ g.frameLattice) : B *ᵥ y ∈ g.frameLattice := by
    rw [hBy]
    exact g.frameLattice.add_mem hy (g.frameLattice.toAddSubgroup.zsmul_mem (hzL hy) _)
  set f := B.mulVecLin.restrictScalars ℚ
  have hf : ∀ y ∈ L, f y ∈ L := fun y hy ↦ hBL y hy
  have hfA : ∀ y ∈ L, (((((β : 𝓞 K) : K) • z).mulVecLin).restrictScalars ℚ) y ∈ L :=
    fun y hy ↦ hzL hy
  set A := ((((((β : 𝓞 K) : K) • z).mulVecLin).restrictScalars ℚ).restrictScalars ℤ).restrict
    hfA
  have hdetZ : LinearMap.det ((f.restrictScalars ℤ).restrict hf) ≠ 0 := by
    have hG : (f.restrictScalars ℤ).restrict hf = 1 + (-2 : ℤ) • A := by
      exact LinearMap.ext fun y ↦ Subtype.ext (hBy y)
    have := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ (n → K)
    have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ L
    rw [hG, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one, map_smul,
      det_one_add_smul]
    omega
  have hcast := Submodule.intCast_det_restrict (g.span_rat_frameLattice_eq_top) hf
  have hdetQ : LinearMap.det f = Algebra.norm ℚ B.det := by
    rw [LinearMap.det_restrictScalars, Matrix.det_mulVecLin]
  have hfdet : LinearMap.det f ≠ 0 := by
    rw [← hcast]
    exact Int.cast_ne_zero.mpr hdetZ
  refine ⟨hBL, fun h0 ↦ hfdet (by rw [hdetQ, h0, Algebra.norm_zero]), ?_⟩
  have h := Submodule.relIndex_comap_eq_natAbs_det (g.span_rat_frameLattice_eq_top) hf hfdet
  change ((L.toAddSubgroup.relIndex (L.comap (f.restrictScalars ℤ)).toAddSubgroup : ℕ) : ℚ) = _
  rw [h, Nat.cast_natAbs, Int.cast_abs, hcast, hdetQ]

end Matrix.GeneralLinearGroup
