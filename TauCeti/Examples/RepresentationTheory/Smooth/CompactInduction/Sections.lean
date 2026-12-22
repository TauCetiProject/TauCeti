/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Sections

/-!
# Examples of sections over the coset space

When the inducing subgroup is the whole group, the coset space is a point and the sections over it
are the inducing module. The zero representation has only the zero section. When the inducing
subgroup is trivial, compact induction is the space `C_c^∞(G, V)` of locally constant functions
with compact support.
-/

public section

open Function Representation Set

namespace TauCeti

/-- For `H = G`, the sections over `G ⧸ H` are the inducing module. -/
example {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommMonoid V] [Module A V] (σ : Representation A (⊤ : Subgroup G) V) [IsSmooth σ] :
    Nonempty (σ.coindSections (univ : Set (G ⧸ (⊤ : Subgroup G))) ≃ₗ[A] V) := by
  have h : (univ : Set (G ⧸ (⊤ : Subgroup G))) = {((1 : G) : G ⧸ (⊤ : Subgroup G))} :=
    (eq_univ_of_forall fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      simp).symm
  rw [h]
  exact ⟨σ.coindSectionsEvalOneEquiv⟩

/-- The zero representation has only the zero section, over every subset of the coset space. -/
example {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommMonoid V] [Module A V] [Subsingleton V] {H : Subgroup G} (σ : Representation A H V)
    (Z : Set (G ⧸ H)) : Subsingleton (σ.compactCoindSections Z) :=
  inferInstance

/-- For the trivial subgroup, compact induction is the space of locally constant functions with
compact support. -/
example {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [AddCommMonoid V] [Module A V] (σ : Representation A (⊥ : Subgroup G) V)
    (f : G → V) :
    (∃ F ∈ σ.compactInduction, F.val = f) ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  -- `G ⧸ ⊥` is `G`, by `g ↦ g⁻¹ ⊥`.
  have hq : IsOpenQuotientMap fun g : G ↦ ((g⁻¹ : G) : G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.isOpenQuotientMap_mk.comp (Homeomorph.inv G).isOpenQuotientMap
  have hinj : Injective fun g : G ↦ ((g⁻¹ : G) : G ⧸ (⊥ : Subgroup G)) := fun x y h ↦ by
    have h' := QuotientGroup.eq.1 h
    rwa [Subgroup.mem_bot, inv_inv, mul_inv_eq_one] at h'
  let e : G ≃ₜ G ⧸ (⊥ : Subgroup G) :=
    (Equiv.ofBijective _ ⟨hinj, hq.surjective⟩).toHomeomorphOfContinuousOpen hq.continuous
      hq.isOpenMap
  have hsupp (F : σ.coindV (⊥ : Subgroup G).subtype) : coindSupport F = e '' support F.val :=
    coindSupport_def F
  have hcov : f ∈ σ.coindV (⊥ : Subgroup G).subtype := mem_coindV.2 fun h x ↦ by
    obtain rfl : h = 1 := Subsingleton.elim _ _
    simp
  have hc (hf : IsLocallyConstant f) : HasCompactSupport f ↔ IsCompact (support f) := by
    have hcl : IsClosed (support f) := (hf.isClopen_fiber 0).compl.isClosed
    rw [HasCompactSupport, tsupport, hcl.closure_eq]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨hl, hcF⟩ := mem_compactInduction_iff_isLocallyConstant.1 hF
    exact ⟨hl, (hc hl).2 (e.isCompact_image.1 (hsupp F ▸ hcF))⟩
  · rintro ⟨hl, hcf⟩
    exact ⟨⟨f, hcov⟩, mem_compactInduction_iff_isLocallyConstant.2
      ⟨hl, (hsupp ⟨f, hcov⟩).symm ▸ e.isCompact_image.2 ((hc hl).1 hcf)⟩, rfl⟩

end TauCeti
