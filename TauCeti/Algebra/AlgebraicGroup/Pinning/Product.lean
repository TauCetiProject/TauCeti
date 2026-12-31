/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Product
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Product
public import TauCeti.Algebra.AlgebraicGroup.Borel.Product
import TauCeti.LinearAlgebra.Pi.SigmaSingle

/-!
# Pinnings of finite products

Let `G k`, for `k` in a finite type, be smooth reductive affine groups over a ring `R` with
connected spectrum, each with a pinning: a split maximal torus `T k`, a Borel subgroup `B k`
containing it, and a trivialization of each simple root space. The products of the tori and of the
Borel subgroups, with the root vectors of the factors, are a pinning of `∏ k, G k`.

The simple roots which index the trivializations are read off from the torus and the Borel
subgroup, so they have to be computed for the product. A positive root of the product is a positive
root of one factor, extended by zero to the character lattices of the others. If the extension of
`α` is the sum of two positive roots, then these belong to the factor of `α`, since a root of
another factor has a nonzero component there. So the simple roots of the product are the simple
roots of the factors.

The character lattice of a split maximal torus of rank `n` is by definition the standard lattice, so
the product of the character lattices of the `T k` is presented as this lattice by an isomorphism
`φ`, as in `TauCeti.SplitMaximalTorus.pi`.

## Main definitions

* `TauCeti.SplitMaximalTorus.piSimpleRootEquiv`: the simple roots of the product are the disjoint
  union of those of the factors.
* `TauCeti.Pinning.pi`: the product of pinnings.

## Main results

* `TauCeti.SplitMaximalTorus.isPositiveRoot_pi_iff` and
  `TauCeti.SplitMaximalTorus.isSimpleRoot_pi_iff`: the positive and the simple roots of a product.
* `TauCeti.Pinning.isSimpleRoot_pi_iff`: the simple roots of the product of pinnings.
* `TauCeti.Pinning.pi_rootVector` and `TauCeti.Pinning.pi_rootVector_of_single_eq`: the root vectors
  of the product.
* `TauCeti.Pinning.reindex_pi`: change of the presentation of the character lattice.
* `TauCeti.SplitMaximalTorus.RootGroups.pinning_pi`: the pinning given by the root groups of a
  product is the product of the pinnings given by the root groups of the factors.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Définition 1.1.
* B. Conrad, *Reductive Group Schemes* (2014), §5.1 and Definition 6.1.1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 (roots of an orthogonal
  sum).
-/

public section

open CategoryTheory CommHopfAlgCat Derivation

universe u

namespace TauCeti

variable {R : Type u} [CommRing R]

section Finite

variable {κ : Type*} [Finite κ] [DecidableEq κ] {H : κ → CommHopfAlgCat.{u} R}
  [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}

namespace SplitMaximalTorus

variable [∀ k, Module.Projective R (Bialgebra.CotangentSpace R (H k))]
  (T : ∀ k, SplitMaximalTorus R (H k) (r k)) (B : ∀ k, HopfIdeal R (H k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- **The positive roots of a product on a factor**: a character of `T k`, extended by zero, is a
positive root of the product exactly when it is a positive root of the factor `k`. -/
@[simp]
theorem isPositiveRoot_pi_single_iff (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ) :
    (pi T φ).IsPositiveRoot (HopfIdeal.pi.{u, u} B) (φ (Pi.single k α)) ↔
      (T k).IsPositiveRoot (B k) α := by
  obtain rfl | hα := eq_or_ne α 0
  · exact iff_of_false (fun h ↦ h.ne_zero (by simp)) fun h ↦ h.ne_zero rfl
  rw [isPositiveRoot_iff, isPositiveRoot_iff, mem_nontrivialAdjointWeights_pi_single_iff,
    adjointWeightSpace_pi_single T φ k hα]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, ?_⟩
  · have h := h _ (Submodule.mem_map_of_mem hx)
    rwa [cotangentLinearEquiv_dualCotangentMap,
      HopfIdeal.derivationComp_projectFactor_mem_lieSubalgebra_pi_iff] at h
  · rintro h _ ⟨x, hx, rfl⟩
    rw [cotangentLinearEquiv_dualCotangentMap,
      HopfIdeal.derivationComp_projectFactor_mem_lieSubalgebra_pi_iff]
    exact h x hx

/-- **The positive roots of a product** of split maximal tori, relative to a product of closed
subgroups, are the positive roots of the factors, extended by zero. -/
theorem isPositiveRoot_pi_iff {χ : ULift.{u} (Fin n) →₀ ℤ} :
    (pi T φ).IsPositiveRoot (HopfIdeal.pi.{u, u} B) χ ↔
      ∃ k α, (T k).IsPositiveRoot (B k) α ∧ φ (Pi.single k α) = χ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, α, -, rfl⟩ :=
      (mem_nontrivialAdjointWeights_pi_iff T φ).1 ((isPositiveRoot_iff ..).1 h).1
    exact ⟨k, α, (isPositiveRoot_pi_single_iff T B φ k α).1 h, rfl⟩
  · rintro ⟨k, α, h, rfl⟩
    exact (isPositiveRoot_pi_single_iff T B φ k α).2 h

/-- **The simple roots of a product on a factor**: a character of `T k`, extended by zero, is a
simple root of the product exactly when it is a simple root of the factor `k`. -/
@[simp]
theorem isSimpleRoot_pi_single_iff (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ) :
    (pi T φ).IsSimpleRoot (HopfIdeal.pi.{u, u} B) (φ (Pi.single k α)) ↔
      (T k).IsSimpleRoot (B k) α := by
  rw [isSimpleRoot_iff, isSimpleRoot_iff, isPositiveRoot_pi_single_iff]
  refine and_congr_right fun hpos ↦ ⟨fun h β γ hβ hγ hα ↦ ?_, fun h β γ hβ hγ hα ↦ ?_⟩
  · exact h _ _ ((isPositiveRoot_pi_single_iff T B φ k β).2 hβ)
      ((isPositiveRoot_pi_single_iff T B φ k γ).2 hγ) (by rw [hα, Pi.single_add, map_add])
  · obtain ⟨i, β, hβ', rfl⟩ := (isPositiveRoot_pi_iff T B φ).1 hβ
    obtain ⟨j, γ, hγ', rfl⟩ := (isPositiveRoot_pi_iff T B φ).1 hγ
    rw [← map_add, φ.injective.eq_iff] at hα
    -- Both summands lie in the factor `k`, since the component of `β` and that of `γ` are nonzero.
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl | hik := eq_or_ne i k
      · exact h β γ hβ' hγ' (Pi.single_injective i (hα.trans (Pi.single_add ..).symm))
      · exact hpos.ne_zero (by simpa [hik.symm] using congrFun hα k)
    · have hi : i = k := by_contra fun hik ↦
        hβ'.ne_zero (by simpa [hij, hik] using (congrFun hα i).symm)
      have hj : j = k := by_contra fun hjk ↦
        hγ'.ne_zero (by simpa [hij.symm, hjk] using (congrFun hα j).symm)
      exact hij (hi.trans hj.symm)

/-- **The simple roots of a product** of split maximal tori, relative to a product of closed
subgroups, are the simple roots of the factors, extended by zero. -/
theorem isSimpleRoot_pi_iff {χ : ULift.{u} (Fin n) →₀ ℤ} :
    (pi T φ).IsSimpleRoot (HopfIdeal.pi.{u, u} B) χ ↔
      ∃ k α, (T k).IsSimpleRoot (B k) α ∧ φ (Pi.single k α) = χ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, α, -, rfl⟩ := (isPositiveRoot_pi_iff T B φ).1 h.isPositiveRoot
    exact ⟨k, α, (isSimpleRoot_pi_single_iff T B φ k α).1 h, rfl⟩
  · rintro ⟨k, α, h, rfl⟩
    exact (isSimpleRoot_pi_single_iff T B φ k α).2 h

/-- **The simple roots of a product** as those of the factors: a simple root of the factor `k` gives
the simple root of the product which extends it by zero. -/
noncomputable def piSimpleRootEquiv :
    (Σ k, {α // (T k).IsSimpleRoot (B k) α}) ≃
      {χ // (pi T φ).IsSimpleRoot (HopfIdeal.pi.{u, u} B) χ} :=
  .ofBijective (fun α ↦
    ⟨φ (Pi.single α.1 α.2.val), (isSimpleRoot_pi_single_iff T B φ _ _).2 α.2.property⟩) <| by
    refine ⟨fun _ _ h ↦ Pi.injective_sigma_single (fun _ ↦ Subtype.val_injective)
      (fun _ α ↦ α.property.isPositiveRoot.ne_zero) (φ.injective (congrArg Subtype.val h)),
      fun χ ↦ ?_⟩
    obtain ⟨k, α, hα, h⟩ := (isSimpleRoot_pi_iff T B φ).1 χ.property
    exact ⟨⟨k, α, hα⟩, Subtype.ext h⟩

/-- The simple root of the product given by a simple root of a factor is its extension by zero. -/
@[simp]
theorem coe_piSimpleRootEquiv_apply (α : Σ k, {α // (T k).IsSimpleRoot (B k) α}) :
    (piSimpleRootEquiv T B φ α : ULift.{u} (Fin n) →₀ ℤ) = φ (Pi.single α.1 α.2.val) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ α)

/-- A simple root of the product is the extension by zero of the simple root of a factor which
corresponds to it. -/
@[simp]
theorem single_piSimpleRootEquiv_symm
    (χ : {χ // (pi T φ).IsSimpleRoot (HopfIdeal.pi.{u, u} B) χ}) :
    φ (Pi.single ((piSimpleRootEquiv T B φ).symm χ).1 ((piSimpleRootEquiv T B φ).symm χ).2.val) =
      χ := by
  rw [← coe_piSimpleRootEquiv_apply, Equiv.apply_symm_apply]

/-- The extension by zero of a simple root of the factor `k` corresponds to this simple root. -/
@[simp]
theorem piSimpleRootEquiv_symm_apply_single (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ)
    (h : (pi T φ).IsSimpleRoot (HopfIdeal.pi.{u, u} B) (φ (Pi.single k α))) :
    (piSimpleRootEquiv T B φ).symm ⟨φ (Pi.single k α), h⟩ =
      ⟨k, α, (isSimpleRoot_pi_single_iff T B φ k α).1 h⟩ :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (coe_piSimpleRootEquiv_apply T B φ ⟨k, α, _⟩).symm)

end SplitMaximalTorus

namespace Pinning

variable [∀ k, Algebra.Smooth R (H k)] [ConnectedSpace (PrimeSpectrum R)]
  (P : ∀ k, Pinning R (H k) (r k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- **The product of pinnings.** For `k` in a finite type, let `P k` be a pinning of the reductive
group `G k`. The product `∏ k, G k` is pinned by the product of the tori, whose character lattice is
presented by `φ`, the product of the Borel subgroups, and the root vectors of the factors: the root
space of a simple root of the factor `k`, extended by zero, is trivialized by `P k`, followed by the
embedding of this factor (`TauCeti.Pinning.pi_rootVector`). -/
noncomputable def pi : Pinning R (iteratedTensorProduct.{u, u} R H) n where
  reductive := .iteratedTensorProduct fun k ↦ (P k).reductive
  torus := SplitMaximalTorus.pi (fun k ↦ (P k).torus) φ
  borel := HopfIdeal.pi.{u, u} fun k ↦ (P k).borel
  isBorel := .pi fun k ↦ (P k).isBorel
  borel_le_torus := by
    rw [SplitMaximalTorus.definingIdeal_pi]
    exact HopfIdeal.pi_mono fun k ↦ (P k).borel_le_torus
  rootSpaceEquiv χ :=
    let e := SplitMaximalTorus.piSimpleRootEquiv (fun k ↦ (P k).torus) (fun k ↦ (P k).borel) φ
    let α := e.symm χ
    (P α.1).rootSpaceEquiv α.2 ≪≫ₗ
      SplitMaximalTorus.adjointWeightSpacePiSingleEquiv (fun k ↦ (P k).torus) φ α.1
        α.2.property.isPositiveRoot.ne_zero ≪≫ₗ
      LinearEquiv.ofEq _ _ (congrArg (fun χ ↦ adjointWeightSpace
        (SplitMaximalTorus.pi (fun k ↦ (P k).torus) φ).coordinateMap.hom (.ofAdd χ))
        (SplitMaximalTorus.single_piSimpleRootEquiv_symm _ _ φ χ))

/-- The torus of the product of pinnings is the product of the tori. -/
@[simp]
theorem pi_torus : (pi P φ).torus = SplitMaximalTorus.pi (fun k ↦ (P k).torus) φ :=
  (rfl)

/-- The Borel subgroup of the product of pinnings is the product of the Borel subgroups. -/
@[simp]
theorem pi_borel : (pi P φ).borel = HopfIdeal.pi.{u, u} fun k ↦ (P k).borel :=
  (rfl)

/-- A character of the torus of `P k`, extended by zero, is a simple root of the product of pinnings
exactly when it is a simple root of `P k`. -/
theorem isSimpleRoot_pi_single_iff (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ) :
    (pi P φ).torus.IsSimpleRoot (pi P φ).borel (φ (Pi.single k α)) ↔
      (P k).torus.IsSimpleRoot (P k).borel α := by
  rw [pi_torus, pi_borel, SplitMaximalTorus.isSimpleRoot_pi_single_iff]

/-- **The simple roots of a product of pinnings** are the simple roots of the factors, extended by
zero. -/
theorem isSimpleRoot_pi_iff {χ : ULift.{u} (Fin n) →₀ ℤ} :
    (pi P φ).torus.IsSimpleRoot (pi P φ).borel χ ↔
      ∃ k α, (P k).torus.IsSimpleRoot (P k).borel α ∧ φ (Pi.single k α) = χ := by
  rw [pi_torus, pi_borel, SplitMaximalTorus.isSimpleRoot_pi_iff]

/-- The root space at a simple root `χ` of the product is trivialized as that of the factor to which
`χ` belongs: if `χ` is the extension by zero of the simple root `α.2` of the factor `α.1`, then the
trivialization is that of `P α.1` at `α.2`, followed by the embedding of this factor. -/
theorem coe_pi_rootSpaceEquiv_apply_of_single_eq
    (χ : {χ // (pi P φ).torus.IsSimpleRoot (pi P φ).borel χ})
    (α : Σ k, {α // (P k).torus.IsSimpleRoot (P k).borel α})
    (h : φ (Pi.single α.1 α.2.val) = χ) (c : R) :
    ((pi P φ).rootSpaceEquiv χ c :
        Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct.{u, u} R H))) =
      dualCotangentMap (projectFactor.{u, u} R H α.1).hom ((P α.1).rootSpaceEquiv α.2 c) := by
  obtain rfl : (SplitMaximalTorus.piSimpleRootEquiv (fun k ↦ (P k).torus)
      (fun k ↦ (P k).borel) φ).symm ⟨χ, by simpa using χ.property⟩ = α :=
    (Equiv.symm_apply_eq _).2
      (Subtype.ext (h.symm.trans (SplitMaximalTorus.coe_piSimpleRootEquiv_apply _ _ φ α).symm))
  -- By definition of `pi`, just above, its trivialization is the composite evaluated here.
  have h := congrArg (fun χ ↦ adjointWeightSpace
    (SplitMaximalTorus.pi (fun k ↦ (P k).torus) φ).coordinateMap.hom (.ofAdd χ)) h
  exact (LinearEquiv.coe_ofEq_apply h _).trans
    (SplitMaximalTorus.coe_adjointWeightSpacePiSingleEquiv_apply _ φ _ _ _)

/-- The root space at a simple root of the factor `k`, extended by zero, is trivialized by `P k`,
followed by the embedding of this factor. -/
@[simp]
theorem coe_pi_rootSpaceEquiv_apply (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ)
    (h : (pi P φ).torus.IsSimpleRoot (pi P φ).borel (φ (Pi.single k α))) (c : R) :
    ((pi P φ).rootSpaceEquiv ⟨φ (Pi.single k α), h⟩ c :
        Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct.{u, u} R H))) =
      dualCotangentMap (projectFactor.{u, u} R H k).hom ((P k).rootSpaceEquiv
        ⟨α, (isSimpleRoot_pi_single_iff P φ k α).1 h⟩ c) :=
  coe_pi_rootSpaceEquiv_apply_of_single_eq P φ ⟨_, h⟩ ⟨k, α, _⟩ rfl c

/-- The root vector at a simple root `χ` of the product is that of the factor to which `χ` belongs:
if `χ` is the extension by zero of the simple root `α.2` of the factor `α.1`, then it is the image
of the root vector of `P α.1` at `α.2` under the embedding of this factor. -/
theorem pi_rootVector_of_single_eq
    (χ : {χ // (pi P φ).torus.IsSimpleRoot (pi P φ).borel χ})
    (α : Σ k, {α // (P k).torus.IsSimpleRoot (P k).borel α})
    (h : φ (Pi.single α.1 α.2.val) = χ) :
    (pi P φ).rootVector χ =
      dualCotangentMap (projectFactor.{u, u} R H α.1).hom ((P α.1).rootVector α.2) := by
  rw [rootVector_def, rootVector_def, coe_pi_rootSpaceEquiv_apply_of_single_eq P φ χ α h]

/-- **The root vectors of the product of pinnings** are those of the factors: the root vector at a
simple root of the factor `k`, extended by zero, is the image of the root vector of `P k` under the
embedding of this factor. -/
@[simp↓]
theorem pi_rootVector (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ)
    (h : (pi P φ).torus.IsSimpleRoot (pi P φ).borel (φ (Pi.single k α))) :
    (pi P φ).rootVector ⟨φ (Pi.single k α), h⟩ =
      dualCotangentMap (projectFactor.{u, u} R H k).hom ((P k).rootVector
        ⟨α, (isSimpleRoot_pi_single_iff P φ k α).1 h⟩) :=
  pi_rootVector_of_single_eq P φ ⟨_, h⟩ ⟨k, α, _⟩ rfl

/-- Reindexing the product of pinnings changes the presentation of the character lattice. -/
@[simp]
theorem reindex_pi (ψ : (ULift.{u} (Fin n) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)) :
    (pi P φ).reindex ψ = pi P (φ.trans ψ) := by
  refine ext_rootVector (by simp) (by simp) fun χ hχ hχ' ↦ ?_
  obtain ⟨k, α, -, rfl⟩ := (isSimpleRoot_pi_iff P (φ.trans ψ)).1 hχ'
  have h : ψ.symm (φ.trans ψ (Pi.single k α)) = φ (Pi.single k α) := by
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  have hφ := h ▸ ((pi P φ).isSimpleRoot_reindex_iff ψ _).1 hχ
  rw [pi_rootVector P (φ.trans ψ) k α hχ', ← pi_rootVector P φ k α hφ,
    reindex_rootVector]
  exact congrArg _ (Subtype.ext h)

end Pinning

end Finite

namespace SplitMaximalTorus.RootGroups

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {H : κ → CommHopfAlgCat.{u} R}
  [∀ k, Algebra.FiniteType R (H k)] [∀ k, Algebra.Smooth R (H k)]
  [ConnectedSpace (PrimeSpectrum R)] {r : κ → ℕ} {n : ℕ}
  {T : ∀ k, SplitMaximalTorus R (H k) (r k)} {ι Y : κ → Type*}
  [∀ k, AddCommGroup (Y k)] {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}

/-- **The pinning given by the root groups of a product** is the product of the pinnings given by
the root groups of the factors. -/
theorem pinning_pi (D : ∀ k, (T k).RootGroups (P k)) (e : (RootPairing.pi P).Equiv Q)
    {B : ∀ k, HopfIdeal R (H k)}
    (hG : ∀ k, reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R (H k)))
    (hBorel : ∀ k, (B k).IsBorelOver R (H k)) (hT : ∀ k, B k ≤ (T k).definingIdeal) :
    (pi D e).pinning (.iteratedTensorProduct hG) (.pi hBorel)
        (by rw [definingIdeal_pi]; exact HopfIdeal.pi_mono hT) =
      Pinning.pi (fun k ↦ (D k).pinning (hG k) (hBorel k) (hT k)) e.weightEquiv.toAddEquiv := by
  refine Pinning.ext_rootVector (by simp) (by simp) fun χ hχ hχ' ↦ ?_
  obtain ⟨k, α, hα, h⟩ := (Pinning.isSimpleRoot_pi_iff _ e.weightEquiv.toAddEquiv).1 hχ'
  obtain ⟨i, rfl⟩ := (D k).exists_root_eq_of_isSimpleRoot
    (by rwa [pinning_torus, pinning_borel] at hα)
  obtain rfl : Q.root (e.indexEquiv ⟨k, i⟩) = χ := by
    rw [← h, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
      RootPairing.Equiv.weightEquiv_single_root]
  rw [Pinning.pi_rootVector_of_single_eq _ _ _ ⟨k, _, hα⟩ h, Pinning.rootVector_def,
    Pinning.rootVector_def, coe_pinning_rootSpaceEquiv_apply, coe_pinning_rootSpaceEquiv_apply,
    coe_pi_rootSpaceEquiv_apply]

end SplitMaximalTorus.RootGroups

end TauCeti
