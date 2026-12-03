/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Hodge–Tate jumps of subobjects and jointly injective families

Let `Γ` be a monoid with `j : Γ → G_{ℚ_p}` and let `f i : T →ₛₗ[φ] S i` be pointwise eventually
equivariant maps with `δ i ∘ φ = γ'`. When each `S i →ₛₗ[δ i] ℂ_[p]` is spanned over `ℂ_[p]` by
its Hodge–Tate maps and pullbacks along `f i` span `T →ₛₗ[γ'] ℂ_[p]`:

* `T →ₛₗ[γ'] ℂ_[p]` is itself spanned over `ℂ_[p]` by its Hodge–Tate maps
  (`PadicComplex.top_le_span_hodgeTateMaps_of_span`);
* when moreover `Set.range j ∈ 𝓝 1`, every weight-`u` Hodge–Tate map on `T` lies in the
  `PadicAlgCl p`-span of pullbacks of weight-`u` Hodge–Tate maps on `S i`
  (`PadicComplex.iSup_range_pull_eq_top`), giving
  `hodgeTateJump j σ γ' u ≤ ∑ i, hodgeTateJump j (τ i) (δ i) u`
  (`PadicComplex.hodgeTateJump_le_sum_of_span`).

We supply the pullback-spanning hypothesis from `ℂ_[p]`-linear independence of coordinate vectors
(`PadicComplex.top_le_span_comp_of_linearIndependent`) and specialize to jointly injective
`R`-linear maps between free `R`-modules along an injective `γ : R →+* ℂ_[p]`
(`PadicComplex.top_le_span_comp_of_jointly_injective`,
`PadicComplex.top_le_span_hodgeTateMaps_of_jointly_injective`,
`PadicComplex.hodgeTateJump_le_sum_of_jointly_injective`,
`PadicComplex.exists_hodgeTateJump_ne_zero_of_jointly_injective`).

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` (`New.Period.top_le_span_pullback`,
`New.Period.exists_jump_of_linearIndependent`, `New.Period.exists_jump_of_jointly_injective`).
-/

public section

open Topology Filter Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

section Span

variable {Γ R R' T ι : Type*} [Monoid Γ] [CommSemiring R] [CommSemiring R']
  [AddCommMonoid T] [Module R' T] {S : ι → Type*} [∀ i, AddCommMonoid (S i)] [∀ i, Module R (S i)]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {σ : Representation R' Γ T}
  {τ : ∀ i, Representation R Γ (S i)} {φ : R' →+* R} {γ' : R' →+* ℂ_[p]} {δ : ι → R →+* ℂ_[p]}
  [∀ i, RingHomCompTriple φ (δ i) γ']

/-- If each `S i →ₛₗ[δ i] ℂ_[p]` is spanned over `ℂ_[p]` by its Hodge–Tate maps and pullbacks
along pointwise eventually equivariant `f i : T →ₛₗ[φ] S i` span `T →ₛₗ[γ'] ℂ_[p]`, then
`T →ₛₗ[γ'] ℂ_[p]` is itself spanned over `ℂ_[p]` by its Hodge–Tate maps. -/
theorem top_le_span_hodgeTateMaps_of_span (f : ∀ i, T →ₛₗ[φ] S i)
    (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (σ g x) = τ i g (f i x))
    (hHT : ∀ i, ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j (τ i) (δ i) v : Set (S i →ₛₗ[δ i] ℂ_[p]))))
    (hspan : ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ i : ι, Set.range fun F : S i →ₛₗ[δ i] ℂ_[p] ↦ F.comp (f i))) :
    ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j σ γ' v : Set (T →ₛₗ[γ'] ℂ_[p]))) := by
  refine hspan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, F, rfl⟩
  let pullL : (S i →ₛₗ[δ i] ℂ_[p]) →ₗ[ℂ_[p]] (T →ₛₗ[γ'] ℂ_[p]) :=
    { toFun := fun G ↦ G.comp (f i), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  refine Submodule.mapsTo_span (f := pullL) (fun G hG ↦ ?_) (hHT i trivial)
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hG
  refine Set.mem_iUnion.mpr ⟨v, ?_⟩
  have hmem := (hodgeTateMaps.pull (γ := δ i) (γ' := γ') v (f i) (hf i) ⟨G, hv⟩).property
  rwa [hodgeTateMaps.pull_apply] at hmem

/-- If `Set.range j ∈ 𝓝 1`, each `S i →ₛₗ[δ i] ℂ_[p]` is spanned over `ℂ_[p]` by its Hodge–Tate
maps, and pullbacks along pointwise eventually equivariant `f i : T →ₛₗ[φ] S i` span
`T →ₛₗ[γ'] ℂ_[p]`, then weight-`u` Hodge–Tate maps on `T` are spanned over `PadicAlgCl p` by
pullbacks of weight-`u` Hodge–Tate maps on `S i`. -/
theorem iSup_range_pull_eq_top (hj : Set.range j ∈ 𝓝 1) (f : ∀ i, T →ₛₗ[φ] S i)
    (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (σ g x) = τ i g (f i x))
    (hHT : ∀ i, ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j (τ i) (δ i) v : Set (S i →ₛₗ[δ i] ℂ_[p]))))
    (hspan : ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ i : ι, Set.range fun F : S i →ₛₗ[δ i] ℂ_[p] ↦ F.comp (f i))) (u : ℤ) :
    ⨆ i : ι, LinearMap.range (hodgeTateMaps.pull (j := j) (γ := δ i) (γ' := γ') u (f i) (hf i)) =
      ⊤ := by
  let fam : (Σ (i : ι) (v : ℤ), hodgeTateMaps j (τ i) (δ i) v) → T →ₛₗ[γ'] ℂ_[p] :=
    fun x ↦ (hodgeTateMaps.pull (γ := δ x.fst) (γ' := γ') x.snd.fst (f x.fst) (hf x.fst)
      x.snd.snd).val
  have hfam_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range fam) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨_, ⟨i, rfl⟩, F, rfl⟩
    let pullL : (S i →ₛₗ[δ i] ℂ_[p]) →ₗ[ℂ_[p]] (T →ₛₗ[γ'] ℂ_[p]) :=
      { toFun := fun G ↦ G.comp (f i), map_add' := fun _ _ ↦ by ext; simp,
        map_smul' := fun _ _ ↦ by ext; simp }
    refine Submodule.mapsTo_span (f := pullL) (fun G hG ↦ ?_) (hHT i trivial)
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hG
    exact ⟨⟨i, v, ⟨G, hv⟩⟩, hodgeTateMaps.pull_apply (γ := δ i) (γ' := γ') v (f i) (hf i) ⟨G, hv⟩⟩
  rw [eq_top_iff]; intro ψ _
  have hmem := mem_span_image_of_mem_hodgeTateMaps (j := j) (ρ := σ) (γ := γ') hj
    (k := fun x ↦ x.snd.fst) (f := fam)
    (fun x ↦ (hodgeTateMaps.pull (γ := δ x.fst) (γ' := γ') x.snd.fst (f x.fst) (hf x.fst)
      x.snd.snd).property) ψ.property (hfam_span trivial)
  have hsub : Submodule.span (PadicAlgCl p) (fam '' {x | x.snd.fst = u}) ≤
      (⨆ i : ι, LinearMap.range (hodgeTateMaps.pull (j := j) (γ := δ i) (γ' := γ') u (f i)
        (hf i))).map (hodgeTateMaps j σ γ' u).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, v, G⟩, hvu, rfl⟩
    rw [Set.mem_ofPred_eq] at hvu; dsimp only at hvu; subst v
    exact ⟨hodgeTateMaps.pull (γ := δ i) (γ' := γ') u (f i) (hf i) G,
      Submodule.mem_iSup_of_mem i ⟨G, rfl⟩, rfl⟩
  obtain ⟨ψ', hψ', hval⟩ := hsub hmem
  rwa [← Subtype.ext hval]

/-- Under the hypotheses of `iSup_range_pull_eq_top`, for a finite family `ι` with
finite-dimensional target weight-`u` spaces,
`hodgeTateJump j σ γ' u ≤ ∑ i, hodgeTateJump j (τ i) (δ i) u`. -/
theorem hodgeTateJump_le_sum_of_span [Fintype ι] (hj : Set.range j ∈ 𝓝 1)
    (f : ∀ i, T →ₛₗ[φ] S i) (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (σ g x) = τ i g (f i x))
    (hHT : ∀ i, ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j (τ i) (δ i) v : Set (S i →ₛₗ[δ i] ℂ_[p]))))
    (hspan : ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ i : ι, Set.range fun F : S i →ₛₗ[δ i] ℂ_[p] ↦ F.comp (f i)))
    (u : ℤ) [∀ i, Module.Finite (PadicAlgCl p) (hodgeTateMaps j (τ i) (δ i) u)] :
    hodgeTateJump j σ γ' u ≤ ∑ i : ι, hodgeTateJump j (τ i) (δ i) u := by
  classical
  let L : (∀ i : ι, hodgeTateMaps j (τ i) (δ i) u) →ₗ[PadicAlgCl p] hodgeTateMaps j σ γ' u :=
    LinearMap.lsum (PadicAlgCl p) (fun i ↦ hodgeTateMaps j (τ i) (δ i) u) (PadicAlgCl p)
      fun i ↦ hodgeTateMaps.pull (γ := δ i) (γ' := γ') u (f i) (hf i)
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← iSup_range_pull_eq_top hj f hf hHT hspan u]
    refine iSup_le fun i _ ⟨G, hG⟩ ↦ ⟨Pi.single i G, ?_⟩
    rw [← hG]
    simp only [L, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun b _ hbi ↦ by
      rw [Pi.single_eq_of_ne hbi, map_zero]).trans (by simp)
  have _ (i : ι) := Module.Free.of_divisionRing (PadicAlgCl p) (hodgeTateMaps j (τ i) (δ i) u)
  have hle := LinearMap.finrank_le_finrank_of_surjective hL
  rw [Module.finrank_pi_fintype] at hle
  simpa [hodgeTateJump_def] using hle

end Span

section Coordinates

variable {R R' T ι κ : Type*} [CommSemiring R] [CommSemiring R'] [AddCommMonoid T] [Module R' T]
  [Finite κ] {S : ι → Type*} [∀ i, AddCommMonoid (S i)] [∀ i, Module R (S i)] {m : ι → Type*}
  {φ : R' →+* R} {γ' : R' →+* ℂ_[p]} {δ : ι → R →+* ℂ_[p]} [∀ i, RingHomCompTriple φ (δ i) γ']

/-- If `e` is a finite `R'`-basis of `T`, `eS i` are `R`-bases of `S i`, and the coordinate
vectors `a ↦ (δ i ((eS i).coord l (f i (e a))))_{i, l}` are `ℂ_[p]`-linearly independent, then
pullbacks of `δ i`-semilinear forms along `f i` span `T →ₛₗ[γ'] ℂ_[p]` over `ℂ_[p]`. -/
theorem top_le_span_comp_of_linearIndependent (e : Basis κ R' T)
    (eS : ∀ i, Basis (m i) R (S i)) (f : ∀ i, T →ₛₗ[φ] S i)
    (h_indep : LinearIndependent ℂ_[p]
      fun (a : κ) (l : Σ i : ι, m i) ↦ δ l.fst ((eS l.fst).coord l.snd (f l.fst (e a)))) :
    ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ i : ι, Set.range fun F : S i →ₛₗ[δ i] ℂ_[p] ↦ F.comp (f i)) := by
  let W : Submodule ℂ_[p] (T →ₛₗ[γ'] ℂ_[p]) :=
    Submodule.span ℂ_[p] (⋃ i : ι, Set.range fun F : S i →ₛₗ[δ i] ℂ_[p] ↦ F.comp (f i))
  let ev := e.semilinearMapEquivFun (K := ℂ_[p]) (σ := γ') (M' := ℂ_[p])
  have htop : ⊤ ≤ W.map ev.toLinearMap := by
    rw [← span_flip_eq_top_iff_linearIndependent.mpr h_indep, Submodule.span_le,
      Set.range_subset_iff]
    rintro ⟨i, l⟩
    refine ⟨((δ i).toSemilinearMap.comp ((eS i).coord l)).comp (f i),
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, _, rfl⟩), ?_⟩
    ext a; simp [ev, flip]
  exact (Submodule.map_le_map_iff_of_injective ev.injective ⊤ W).mp (le_top.trans htop)

end Coordinates

section JointlyInjective

variable {Γ R T ι : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Module.Finite R T] [Module.Free R T] {S : ι → Type*} [∀ i, AddCommGroup (S i)]
  [∀ i, Module R (S i)] [∀ i, Module.Finite R (S i)] [∀ i, Module.Free R (S i)]
  {γ : R →+* ℂ_[p]}

/-- For a finite jointly injective family of `R`-linear maps `f i : T →ₗ[R] S i` between finite
free `R`-modules and an injective `γ : R →+* ℂ_[p]`, pullbacks along `f i` span `T →ₛₗ[γ] ℂ_[p]`
over `ℂ_[p]`. -/
theorem top_le_span_comp_of_jointly_injective [Finite ι] (hγ : Function.Injective γ)
    (f : ∀ i, T →ₗ[R] S i) (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0) :
    ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ i : ι, Set.range fun F : S i →ₛₗ[γ] ℂ_[p] ↦ F.comp (f i)) := by
  let _ : Algebra R ℂ_[p] := γ.toAlgebra
  have _ : FaithfulSMul R ℂ_[p] := (faithfulSMul_iff_algebraMap_injective R ℂ_[p]).mpr hγ
  let e := Module.Free.chooseBasis R T
  let eS (i : ι) := Module.Free.chooseBasis R (S i)
  let coords : T →ₗ[R] (Σ i : ι, Module.Free.ChooseBasisIndex R (S i)) → R :=
    { toFun := fun x l ↦ (eS l.fst).coord l.snd (f l.fst x),
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  have hker : LinearMap.ker coords = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx ↦
    hinj x fun i ↦ (eS i).ext_elem fun l ↦ by simpa [coords] using congrFun hx ⟨i, l⟩
  have h_indep := (linearIndependent_algebraMap_comp_iff (R := R) (S := ℂ_[p])).mpr
    (e.linearIndependent.map' coords hker)
  exact top_le_span_comp_of_linearIndependent (φ := RingHom.id R) (δ := fun _ ↦ γ) e eS f h_indep

/-- For a finite jointly injective family of pointwise eventually equivariant `R`-linear maps
`f i : T →ₗ[R] S i` between finite free `R`-modules and an injective `γ : R →+* ℂ_[p]`, if each
`S i →ₛₗ[γ] ℂ_[p]` is spanned over `ℂ_[p]` by its Hodge–Tate maps, then so is
`T →ₛₗ[γ] ℂ_[p]`. -/
theorem top_le_span_hodgeTateMaps_of_jointly_injective [Monoid Γ] [Finite ι]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}
    {τ : ∀ i, Representation R Γ (S i)} (hγ : Function.Injective γ) (f : ∀ i, T →ₗ[R] S i)
    (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (ρ g x) = τ i g (f i x))
    (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0)
    (hHT : ∀ i, ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j (τ i) γ v : Set (S i →ₛₗ[γ] ℂ_[p])))) :
    ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j ρ γ v : Set (T →ₛₗ[γ] ℂ_[p]))) :=
  top_le_span_hodgeTateMaps_of_span f hf hHT (top_le_span_comp_of_jointly_injective hγ f hinj)

/-- For a finite family of jointly injective, pointwise eventually equivariant `R`-linear maps
`f i : T →ₗ[R] S i` between finite free `R`-modules and an injective `γ : R →+* ℂ_[p]`, if
`Set.range j ∈ 𝓝 1` and each `S i →ₛₗ[γ] ℂ_[p]` is spanned over `ℂ_[p]` by its Hodge–Tate maps,
then `hodgeTateJump j ρ γ u ≤ ∑ i, hodgeTateJump j (τ i) γ u`. -/
theorem hodgeTateJump_le_sum_of_jointly_injective [Monoid Γ] [Fintype ι]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    {ρ : Representation R Γ T} {τ : ∀ i, Representation R Γ (S i)} (hj : Set.range j ∈ 𝓝 1)
    (hγ : Function.Injective γ) (f : ∀ i, T →ₗ[R] S i)
    (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (ρ g x) = τ i g (f i x))
    (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0)
    (hHT : ∀ i, ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j (τ i) γ v : Set (S i →ₛₗ[γ] ℂ_[p])))) (u : ℤ) :
    hodgeTateJump j ρ γ u ≤ ∑ i : ι, hodgeTateJump j (τ i) γ u := by
  have _ (i : ι) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j (τ i) γ u) := by
    have : Module.Finite ℂ_[p] (S i →ₛₗ[γ] ℂ_[p]) := Module.Finite.equiv
      ((Module.Free.chooseBasis R (S i)).semilinearMapEquivFun (K := ℂ_[p]) (σ := γ)
        (M' := ℂ_[p])).symm
    exact finite_hodgeTateMaps hj u
  exact hodgeTateJump_le_sum_of_span hj f hf hHT
    (top_le_span_comp_of_jointly_injective hγ f hinj) u

/-- Under the hypotheses of `hodgeTateJump_le_sum_of_jointly_injective`, every nonzero Hodge–Tate
jump of `T` at `γ` occurs as a jump of some `S i` at `γ`. -/
theorem exists_hodgeTateJump_ne_zero_of_jointly_injective [Monoid Γ] [Finite ι]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    {ρ : Representation R Γ T} {τ : ∀ i, Representation R Γ (S i)} (hj : Set.range j ∈ 𝓝 1)
    (hγ : Function.Injective γ) (f : ∀ i, T →ₗ[R] S i)
    (hf : ∀ i x, ∀ᶠ g in comap j (𝓝 1), f i (ρ g x) = τ i g (f i x))
    (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0)
    (hHT : ∀ i, ⊤ ≤ Submodule.span ℂ_[p]
      (⋃ v : ℤ, (hodgeTateMaps j (τ i) γ v : Set (S i →ₛₗ[γ] ℂ_[p]))))
    (u : ℤ) (hu : hodgeTateJump j ρ γ u ≠ 0) :
    ∃ i : ι, hodgeTateJump j (τ i) γ u ≠ 0 := by
  let _ := Fintype.ofFinite ι
  by_contra! hzero
  exact hu (Nat.eq_zero_of_le_zero <|
    (hodgeTateJump_le_sum_of_jointly_injective hj hγ f hf hinj hHT u).trans (by simp [hzero]))

end JointlyInjective

end PadicComplex
