/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence

/-!
# Transport of the cyclic Glauberman correspondence

Let `S` act on `Γ` and `S'` on `Γ'` by automorphisms, let `f : Γ ≃* Γ'` be an isomorphism and
`φ : S →* S'` a homomorphism with `f (s • g) = φ s • f g`. The canonical extension of a character
`χ` of `Γ'` to `Γ' ⋊ S'` pulls back along `f` and `φ` to the canonical extension of `χ ∘ f` to
`Γ ⋊ S`. When `S` and `S'` are cyclic and `φ` is surjective, `f` therefore identifies the cyclic
Glauberman correspondences of the two actions. In particular the correspondence depends only on the
action through a quotient of `S`, and it is compatible with isomorphisms of actions.

## Main results

* `TauCeti.IsCanonicalExtension.comp_map_mulEquiv`: pullback of canonical extensions.
* `TauCeti.cyclicCorrespondent_comp_mulEquiv_apply` and
  `TauCeti.cyclicCorrespondentInv_comp_mulEquiv`: the cyclic correspondence and its inverse are
  compatible with `f`.
* `TauCeti.cyclicCorrespondent_apply_of_smul_eq` and
  `TauCeti.cyclicCorrespondentInv_apply_of_smul_eq`: for the trivial action both are the identity.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 3, p. 1472.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ Γ' S S' : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group Γ']
  [Group S] [Group S'] [MulDistribMulAction S Γ] [MulDistribMulAction S' Γ'] [Finite Γ]
  (f : Γ ≃* Γ') (φ : S →* S')

omit [IsAlgClosed k] in
/-- **Canonical extensions pull back along equivariant isomorphisms.** If `f : Γ ≃* Γ'` satisfies
`f (s • g) = φ s • f g`, the pullback along `f` and `φ` of the canonical extension of `χ` to
`Γ' ⋊ S'` is the canonical extension of `χ ∘ f` to `Γ ⋊ S`. -/
theorem IsCanonicalExtension.comp_map_mulEquiv (hf : ∀ (s : S) (g : Γ), f (s • g) = φ s • f g)
    {χ : Γ' → k} (hχ : χ ∈ irreducibleCharacters k Γ')
    {ψ : Γ' ⋊[MulDistribMulAction.toMulAut S' Γ'] S' → k}
    (h : IsCanonicalExtension (MulDistribMulAction.toMulAut S' Γ') χ ψ) :
    IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) (χ ∘ f)
      (ψ ∘ SemidirectProduct.map (f : Γ →* Γ') φ fun s ↦ by ext g; exact hf s g) := by
  obtain ⟨-, hinl, n, ρ, rfl, hdet⟩ := isCanonicalExtension_iff.1 h
  let ι : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* Γ' ⋊[MulDistribMulAction.toMulAut S' Γ'] S' :=
    SemidirectProduct.map (f : Γ →* Γ') φ fun s ↦ by ext g; exact hf s g
  have hc : Representation.character (ρ.comp ι) ∘ inl = χ ∘ f := by
    funext g
    rw [Representation.character_comp, ← hinl]
    simp [ι]
  have hirr : Representation.IsIrreducible (ρ.comp ι) :=
    Representation.isIrreducible_of_character_comp_mem_irreducibleCharacters (ρ.comp ι) inl
      (hc ▸ f.comp_mem_irreducibleCharacters_iff.2 hχ)
  refine isCanonicalExtension_iff.2
    ⟨character_mem_irreducibleCharacters (ρ.comp ι), hc, n, ρ.comp ι, rfl, fun s ↦ ?_⟩
  simpa [ι] using hdet (φ s)

variable {f φ} [Finite S] [IsCyclic S]

/-- **The cyclic correspondence is compatible with equivariant isomorphisms.** If `φ : S →* S'` is
surjective and `f : Γ ≃* Γ'` satisfies `f (s • g) = φ s • f g`, the correspondent of `χ ∘ f` for `S`
is the correspondent of `χ` for `S'`, read through `f`. -/
theorem cyclicCorrespondent_comp_mulEquiv_apply (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hφ : Function.Surjective φ) (hf : ∀ (s : S) (g : Γ), f (s • g) = φ s • f g) {χ : Γ' → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k S' Γ') {x : FixedPoints.subgroup S Γ}
    {x' : FixedPoints.subgroup S' Γ'} (hx : f x = x') :
    cyclicCorrespondent S (χ ∘ f) x = cyclicCorrespondent S' χ x' := by
  have : Finite Γ' := .of_equiv _ f.toEquiv
  have : Finite S' := .of_surjective φ hφ
  have : IsCyclic S' := isCyclic_of_surjective φ hφ
  have hcop' : (Nat.card Γ').Coprime (Nat.card S') := by
    rw [← Nat.card_congr f.toEquiv]
    exact hcop.coprime_dvd_right (Subgroup.card_dvd_of_surjective hφ)
  have hχirr := (mem_invariantIrreducibleCharacters_iff.1 hχ).1
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension
    (φ := MulDistribMulAction.toMulAut S' Γ') hcop' hχirr
    (mem_invariantIrreducibleCharacters_iff.1 hχ).2
  -- `f` restricts to an isomorphism of the fixed subgroups.
  have hmem (g : Γ) : g ∈ FixedPoints.subgroup S Γ ↔ f g ∈ FixedPoints.subgroup S' Γ' := by
    simp only [FixedPoints.mem_subgroup, hφ.forall, ← hf, f.injective.eq_iff]
  have hmap : (FixedPoints.subgroup S Γ).map (f : Γ →* Γ') = FixedPoints.subgroup S' Γ' := by
    ext g'
    obtain ⟨g, rfl⟩ := f.surjective g'
    simpa using hmem g
  let δ : FixedPoints.subgroup S Γ ≃* FixedPoints.subgroup S' Γ' :=
    (f.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)
  have hδ (t : FixedPoints.subgroup S Γ) : (δ t : Γ') = f t := by simp [δ]
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.1 ‹IsCyclic S›
  have ha' : zpowers (φ a) = ⊤ := by
    rw [← MonoidHom.map_zpowers, ha, Subgroup.map_top_of_surjective φ hφ]
  obtain ⟨ε, hε⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop' hχirr
  have heq := ((hψ.comp_map_mulEquiv f φ hf hχirr).cyclicCorrespondent_eq_iff hcop
    (f.comp_mem_irreducibleCharacters_iff.2 hχirr) ha
    (β := cyclicCorrespondent S' χ ∘ δ)).2
    ⟨δ.comp_mem_irreducibleCharacters_iff.2
      (cyclicCorrespondent_mem_irreducibleCharacters hcop' hχ), ε, fun t ↦ by
        simpa [hδ] using hε (φ a) ha' (δ t)⟩
  rw [heq, Function.comp_apply, show δ x = x' from Subtype.ext ((hδ x).trans hx)]

/-- **The inverse cyclic correspondence is compatible with equivariant isomorphisms.** If
`φ : S →* S'` is surjective, `f : Γ ≃* Γ'` satisfies `f (s • g) = φ s • f g`, and the functions `β`
and `β'` on the fixed subgroups correspond under `f`, then so do their inverse correspondents. -/
theorem cyclicCorrespondentInv_comp_mulEquiv (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hφ : Function.Surjective φ) (hf : ∀ (s : S) (g : Γ), f (s • g) = φ s • f g)
    {β : FixedPoints.subgroup S Γ → k} {β' : FixedPoints.subgroup S' Γ' → k}
    (hβ' : β' ∈ irreducibleCharacters k (FixedPoints.subgroup S' Γ'))
    (h : ∀ (x : FixedPoints.subgroup S Γ) (x' : FixedPoints.subgroup S' Γ'), f x = x' →
      β x = β' x') :
    cyclicCorrespondentInv S β = cyclicCorrespondentInv S' β' ∘ f := by
  have : Finite Γ' := .of_equiv _ f.toEquiv
  have : Finite S' := .of_surjective φ hφ
  have : IsCyclic S' := isCyclic_of_surjective φ hφ
  have hcop' : (Nat.card Γ').Coprime (Nat.card S') := by
    rw [← Nat.card_congr f.toEquiv]
    exact hcop.coprime_dvd_right (Subgroup.card_dvd_of_surjective hφ)
  have hχ := cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop' hβ'
  obtain ⟨hirr, hinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  have hχf : cyclicCorrespondentInv S' β' ∘ f ∈ invariantIrreducibleCharacters k S Γ :=
    mem_invariantIrreducibleCharacters_iff.2 ⟨f.comp_mem_irreducibleCharacters_iff.2 hirr,
      fun s g ↦ by rw [Function.comp_apply, hf, hinv, Function.comp_apply]⟩
  rw [← cyclicCorrespondentInv_cyclicCorrespondent hcop hχf]
  congr 1
  funext x
  have hx : f x ∈ FixedPoints.subgroup S' Γ' := by
    rw [FixedPoints.mem_subgroup, hφ.forall]
    intro s
    rw [← hf, (FixedPoints.mem_subgroup S Γ _).1 x.property s]
  rw [cyclicCorrespondent_comp_mulEquiv_apply hcop hφ hf hχ (x' := ⟨f x, hx⟩) rfl,
    cyclicCorrespondent_cyclicCorrespondentInv hcop' hβ', h x ⟨f x, hx⟩ rfl]

/-- **The trivial action**: for the trivial action of a cyclic group the correspondent of `χ` is
`χ`. -/
theorem cyclicCorrespondent_apply_of_smul_eq
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (h : ∀ (s : S) (g : Γ), s • g = g) {χ : Γ → k}
    (hχ : χ ∈ irreducibleCharacters k Γ) (x : FixedPoints.subgroup S Γ) :
    cyclicCorrespondent S χ x = χ x := by
  have hext : ∀ φ : S →* MulAut Γ, φ = 1 → IsCanonicalExtension φ χ fun y ↦ χ y.left := by
    rintro _ rfl
    exact isCanonicalExtension_one_left hχ
  have hψ := hext (MulDistribMulAction.toMulAut S Γ) (by ext s g; exact h s g)
  have htop : FixedPoints.subgroup S Γ = ⊤ :=
    eq_top_iff.2 fun g _ ↦ (FixedPoints.mem_subgroup S Γ g).2 fun s ↦ h s g
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.1 ‹IsCyclic S›
  refine congrFun ((hψ.cyclicCorrespondent_eq_iff hcop hχ ha (β := fun x ↦ χ x)).2
    ⟨?_, 1, fun t ↦ ?_⟩) x
  · rw [restrict_mem_irreducibleCharacters_congr htop]
    exact (topEquiv (G := Γ)).comp_mem_irreducibleCharacters_iff.2 hχ
  · simp [h]

/-- **The trivial action**: for the trivial action of a cyclic group the inverse
correspondent of `β` is `β`. -/
theorem cyclicCorrespondentInv_apply_of_smul_eq
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (h : ∀ (s : S) (g : Γ), s • g = g)
    {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (x : FixedPoints.subgroup S Γ) :
    cyclicCorrespondentInv S β x = β x := by
  rw [← cyclicCorrespondent_apply_of_smul_eq hcop h (mem_invariantIrreducibleCharacters_iff.1
    (cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop hβ)).1 x,
    cyclicCorrespondent_cyclicCorrespondentInv hcop hβ]

end TauCeti
