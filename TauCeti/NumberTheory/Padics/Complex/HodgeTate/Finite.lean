module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump


/-!
# Finiteness and total-multiplicity bounds for Hodge–Tate jump spaces

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we show that whenever the image
of `j : Γ →* Gal(ℚ̄_p / ℚ_p)` is a neighbourhood of `1` and the ambient `ℂ_p`-space of
`γ`-semilinear forms `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional:

* `PadicComplex.finite_hodgeTateMaps`: each Hodge–Tate weight space `hodgeTateMaps j ρ γ u` is
  finite-dimensional over `PadicAlgCl p`.
* `PadicComplex.hodgeTateJump_eq_zero_iff`: `hodgeTateJump j ρ γ u = 0` iff
  `hodgeTateMaps j ρ γ u = ⊥`.
* `PadicComplex.sum_hodgeTateJump_le_finrank`: for any finite set of weights `s : Finset ℤ`,
  `∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`.
* `PadicComplex.finite_support_hodgeTateJump`: only finitely many weights `u : ℤ` have nonzero
  `hodgeTateJump j ρ γ u`.
* `PadicComplex.exists_hasHodgeTateJumps`: there exists a (necessarily unique) multiset `J` of
  Hodge–Tate jumps for `(j, ρ, γ)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean`
(`New.Period.finite_hodgeTateMaps`) and `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`
(`New.Period.jump_eq_zero_iff`, `New.Period.exists_jump_bound`).
-/

public section

open Topology Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}
  {γ : R →+* ℂ_[p]}

/-- If `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, then each
Hodge–Tate weight space `hodgeTateMaps j ρ γ u` is finite-dimensional over `PadicAlgCl p`. -/
theorem finite_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])]
    (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) := by
  obtain ⟨s, hs_sub, hspan, hli⟩ :=
    exists_linearIndependent ℂ_[p] (hodgeTateMaps j ρ γ u : Set (T →ₛₗ[γ] ℂ_[p]))
  have hs_fin : s.Finite := hli.finite
  have h_le : hodgeTateMaps j ρ γ u ≤ Submodule.span (PadicAlgCl p) s := fun φ hφ ↦ by
    have hmem := mem_span_image_of_mem_hodgeTateMaps hj (f := (Subtype.val : s → _))
      (k := fun _ ↦ u) (fun x ↦ hs_sub x.property) hφ
      (by simpa [Subtype.range_coe_subtype] using hspan.ge (Submodule.subset_span hφ))
    simpa [Subtype.range_coe_subtype] using hmem
  exact Module.Finite.of_fg ((Submodule.fg_span hs_fin).of_le h_le)

/-- Under the finiteness assumptions of `finite_hodgeTateMaps`, `hodgeTateJump j ρ γ u = 0` iff
the weight-`u` Hodge–Tate space is trivial. -/
theorem hodgeTateJump_eq_zero_iff (hj : Set.range j ∈ 𝓝 1) [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])]
    (u : ℤ) : hodgeTateJump j ρ γ u = 0 ↔ hodgeTateMaps j ρ γ u = ⊥ := by
  have := finite_hodgeTateMaps (ρ := ρ) (γ := γ) hj u
  rw [hodgeTateJump_def, Submodule.finrank_eq_zero]

/-- A family of `PadicAlgCl p`-linearly independent elements chosen from distinct Hodge–Tate weight
spaces is `ℂ_[p]`-linearly independent. -/
theorem linearIndependent_sigma_of_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1)
    {ι : ℤ → Type*} {f : ∀ u, ι u → T →ₛₗ[γ] ℂ_[p]}
    (hf : ∀ u i, f u i ∈ hodgeTateMaps j ρ γ u)
    (hli : ∀ u, LinearIndependent (PadicAlgCl p) (f u)) :
    LinearIndependent ℂ_[p] (fun x : Σ u, ι u ↦ f x.fst x.snd) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc ⟨u, i⟩ hui
  by_contra hci
  -- Separate the `(u, i)` term from the remaining terms; its negation lies in the `ℂ_p`-span
  -- of the other basis vectors, hence in the `PadicAlgCl p`-span of the weight-`u` ones.
  let t : Finset (Σ v, ι v) := s.erase ⟨u, i⟩
  have hsum : f u i = ∑ x ∈ t, (-(c ⟨u, i⟩)⁻¹ * c x) • f x.fst x.snd := by
    have h1 : c ⟨u, i⟩ • f u i + ∑ x ∈ t, c x • f x.fst x.snd = 0 := by
      dsimp only [t]
      rwa [Finset.add_sum_erase s (fun x ↦ c x • f x.fst x.snd) hui]
    have h2 : c ⟨u, i⟩ • f u i = ∑ x ∈ t, (-c x) • f x.fst x.snd := by
      rw [eq_neg_of_add_eq_zero_left h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ (neg_smul (c x) (f x.fst x.snd)).symm
    calc f u i = (c ⟨u, i⟩)⁻¹ • (c ⟨u, i⟩ • f u i) := by rw [inv_smul_smul₀ hci]
      _ = (c ⟨u, i⟩)⁻¹ • ∑ x ∈ t, (-c x) • f x.fst x.snd := by rw [h2]
      _ = ∑ x ∈ t, (-(c ⟨u, i⟩)⁻¹ * c x) • f x.fst x.snd := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]; ring_nf
  have hspan : f u i ∈ Submodule.span ℂ_[p] (Set.range fun x : t ↦ f x.val.fst x.val.snd) := by
    rw [hsum]
    exact Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  have hmem := mem_span_image_of_mem_hodgeTateMaps hj
    (f := fun x : t ↦ f x.val.fst x.val.snd) (k := fun x : t ↦ x.val.fst)
    (fun x ↦ hf x.val.fst x.val.snd) (hf u i) hspan
  have hsub : ((fun x : t ↦ f x.val.fst x.val.snd) '' {x : t | x.val.fst = u}) ⊆
      f u '' {j : ι u | j ≠ i} := by
    rintro _ ⟨⟨⟨v, j⟩, hj_mem⟩, hv : v = u, rfl⟩
    subst hv
    have hne : (⟨v, j⟩ : Σ w, ι w) ≠ ⟨v, i⟩ := Finset.ne_of_mem_erase hj_mem
    exact ⟨j, fun hji ↦ hne (by subst hji; rfl), rfl⟩
  have hmem' : f u i ∈ Submodule.span (PadicAlgCl p) (f u '' {j : ι u | j ≠ i}) :=
    Submodule.span_mono hsub hmem
  exact (hli u).notMem_span_image (fun h : i ≠ i ↦ h rfl) hmem'

/-- For any finite set of weights `s : Finset ℤ`, the sum of the Hodge–Tate jump multiplicities
over `s` is at most `Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p])`. -/
theorem sum_hodgeTateJump_le_finrank (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] (s : Finset ℤ) :
    ∑ u ∈ s, hodgeTateJump j ρ γ u ≤ Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := by
  have (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u) :=
    finite_hodgeTateMaps hj u
  let b (u : ℤ) := Module.Basis.ofVectorSpace (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  let ι (u : ℤ) := Module.Basis.ofVectorSpaceIndex (PadicAlgCl p) (hodgeTateMaps j ρ γ u)
  have hfin (u : ℤ) : Finite (ι u) := Module.Finite.finite_basis (b u)
  let _ (u : ℤ) : Fintype (ι u) := Fintype.ofFinite (ι u)
  have hli := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
    (f := fun u (i : ι u) ↦ (b u i).val)
    (fun u i ↦ (b u i).property)
    (fun u ↦ (b u).linearIndependent.map' (hodgeTateMaps j ρ γ u).subtype
      (Submodule.ker_subtype _))
  let e : (Σ u : s, ι u.val) → Σ u : ℤ, ι u := fun x ↦ ⟨x.fst.val, x.snd⟩
  have he : Function.Injective e := by
    rintro ⟨⟨u₁, hu₁⟩, i₁⟩ ⟨⟨u₂, hu₂⟩, i₂⟩ h
    cases h
    rfl
  have hcard := (hli.comp e he).fintype_card_le_finrank
  rw [Fintype.card_sigma, Finset.sum_coe_sort s (fun u ↦ Fintype.card (ι u))] at hcard
  simpa [hodgeTateJump_def, Module.finrank_eq_card_basis (b _)] using hcard

/-- Only finitely many weights `u : ℤ` have nonzero `hodgeTateJump j ρ γ u`. -/
theorem finite_support_hodgeTateJump (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    {u : ℤ | hodgeTateJump j ρ γ u ≠ 0}.Finite := by
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) + 1)
  have h1 : s.card ≤ ∑ u ∈ s, hodgeTateJump j ρ γ u := by
    calc s.card = ∑ _u ∈ s, 1 := by simp
      _ ≤ ∑ u ∈ s, hodgeTateJump j ρ γ u :=
        Finset.sum_le_sum fun u hu ↦ Nat.pos_of_ne_zero (hs_sub hu)
  have h2 := sum_hodgeTateJump_le_finrank (ρ := ρ) (γ := γ) hj s
  omega

/-- Whenever `Set.range j ∈ 𝓝 1` and `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`, there
exists a multiset `J : Multiset ℤ` of Hodge–Tate jumps (`HasHodgeTateJumps j ρ γ J`). -/
theorem exists_hasHodgeTateJumps (hj : Set.range j ∈ 𝓝 1)
    [Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p])] :
    ∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J := by
  classical
  let s : Finset ℤ := (finite_support_hodgeTateJump (ρ := ρ) (γ := γ) hj).toFinset
  refine ⟨s.val.bind fun u ↦ Multiset.replicate (hodgeTateJump j ρ γ u) u,
    (hasHodgeTateJumps_iff j ρ γ _).mpr fun u ↦ ?_⟩
  rw [Multiset.count_bind]
  have hsum :
      (s.val.map fun v ↦ Multiset.count u (Multiset.replicate (hodgeTateJump j ρ γ v) v)).sum =
      ∑ v ∈ s, if v = u then hodgeTateJump j ρ γ v else 0 := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    exact Multiset.map_congr rfl fun v _ ↦ Multiset.count_replicate u v _
  rw [hsum, Finset.sum_ite_eq']
  by_cases hu : u ∈ s
  · simp [hu]
  · have hzero : hodgeTateJump j ρ γ u = 0 := by simpa [s] using hu
    simp [hu, hzero]

end PadicComplex

end
