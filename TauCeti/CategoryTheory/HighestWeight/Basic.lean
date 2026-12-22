/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.CategoryTheory.Abelian.Injective.Envelope
public import TauCeti.CategoryTheory.Abelian.Projective.Cover
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Standard and costandard objects for a partially ordered set of simple objects

Let `L(λ)` be pairwise nonisomorphic simple objects of an abelian category, with labels in a
partially ordered set. A *highest weight system* consists of an object `Δ(λ)` with head `L(λ)` and
an object `∇(λ)` with socle `L(λ)` for every `λ`, such that all other composition factors of `Δ(λ)`
and `∇(λ)` are of the form `L(ν)` with `ν < λ`. Weyl modules and dual Weyl modules are the main
example. The set of labels can be infinite, and the category need not have enough projectives.

From these conditions alone, `Hom(Δ(λ), ∇(μ)) = 0` for `λ ≠ μ`, and `Hom(Δ(λ), ∇(λ))` is
`End(L(λ))`. If also `Ext¹(Δ(λ), ∇(μ)) = 0`, then `Ext¹(Δ(λ), L(μ)) ≠ 0` implies `λ < μ`, and
`Ext¹(Δ(λ), M)` is finitely generated for every `M` of finite length with composition factors
`L(ν)`.

## Main definitions

* `TauCeti.HighestWeightSystem`: the data above.
* `TauCeti.HighestWeightSystem.ofSimple`: the system with `Δ(λ) = ∇(λ) = L(λ)`.
* `TauCeti.HighestWeightSystem.HasLabelsIn`: finite filtrations with factors `L(ν)`, `ν ∈ S`.

## Main results

* `TauCeti.HighestWeightSystem.standard_hom_costandard_eq_zero`: `Hom(Δ(λ), ∇(μ)) = 0` for `λ ≠ μ`.
* `TauCeti.HighestWeightSystem.endSimpleEquiv`: `End(L(λ)) ≃ Hom(Δ(λ), ∇(λ))`.
* `TauCeti.HighestWeightSystem.lt_of_ext_standard_simple_ne_zero`: `Ext¹(Δ(λ), L(μ)) ≠ 0` implies
  `λ < μ`.
* `TauCeti.HighestWeightSystem.lt_of_ext_simple_costandard_ne_zero`: `Ext¹(L(λ), ∇(μ)) ≠ 0` implies
  `μ < λ`.
* `TauCeti.HighestWeightSystem.finite_ext_standard`: `Ext¹(Δ(λ), M)` is finitely generated.

## References

* E. Cline, B. Parshall, L. Scott, *Finite dimensional algebras and highest weight categories*,
  J. reine angew. Math. 391 (1988), 85–99.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2 and II.4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace TauCeti

universe t

/-- Objects `Δ(λ)` with simple head `L(λ)` and `∇(λ)` with simple socle `L(λ)`, all of whose other
composition factors are `L(ν)` with `ν < λ`. -/
structure HighestWeightSystem (C : Type*) [Category* C] [Abelian C] (Λ : Type*)
    [PartialOrder Λ] where
  /-- The simple object `L(λ)`. -/
  simple : Λ → C
  /-- The standard object `Δ(λ)`. -/
  standard : Λ → C
  /-- The costandard object `∇(λ)`. -/
  costandard : Λ → C
  /-- The projection of `Δ(λ)` onto its head. -/
  head (lam : Λ) : standard lam ⟶ simple lam
  /-- The inclusion of the socle of `∇(λ)`. -/
  socle (lam : Λ) : simple lam ⟶ costandard lam
  simple_simple (lam : Λ) : Simple (simple lam)
  eq_of_iso {lam mu : Λ} (e : simple lam ≅ simple mu) : lam = mu
  isEssentialEpi_head (lam : Λ) : IsEssentialEpi (head lam)
  isEssentialMono_socle (lam : Λ) : IsEssentialMono (socle lam)
  /-- The radical of `Δ(λ)` has composition factors `L(ν)` with `ν < λ`. -/
  kernel_head (lam : Λ) : (ExactStructure.abelian C).hasFiniteFlag
    (ObjectProperty.ofObj fun nu : Set.Iio lam => simple nu).isoClosure (kernel (head lam))
  /-- The quotient of `∇(λ)` by its socle has composition factors `L(ν)` with `ν < λ`. -/
  cokernel_socle (lam : Λ) : (ExactStructure.abelian C).hasFiniteFlag
    (ObjectProperty.ofObj fun nu : Set.Iio lam => simple nu).isoClosure (cokernel (socle lam))

namespace HighestWeightSystem

variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [PartialOrder Λ]
  (H : HighestWeightSystem C Λ) {S T : Set Λ} {M : C} {lam mu : Λ}

attribute [instance] simple_simple

instance : Epi (H.head lam) := (H.isEssentialEpi_head lam).epi

instance : Mono (H.socle lam) := (H.isEssentialMono_socle lam).mono

/-- The objects with a finite filtration whose factors are `L(ν)` with `ν ∈ S`. -/
abbrev HasLabelsIn (S : Set Λ) : ObjectProperty C :=
  (ExactStructure.abelian C).hasFiniteFlag
    (ObjectProperty.ofObj fun nu : S => H.simple nu).isoClosure

/-- Pairwise nonisomorphic simple objects form a highest weight system with
`Δ(λ) = ∇(λ) = L(λ)`, for any partial order on the labels. This is the highest weight system of a
semisimple category. -/
@[expose, simps]
noncomputable def ofSimple (L : Λ → C) [∀ lam, Simple (L lam)]
    (hL : ∀ {lam mu : Λ}, (L lam ≅ L mu) → lam = mu) : HighestWeightSystem C Λ where
  simple := L
  standard := L
  costandard := L
  head lam := 𝟙 (L lam)
  socle lam := 𝟙 (L lam)
  simple_simple := inferInstance
  eq_of_iso := hL
  isEssentialEpi_head _ := isEssentialEpi_of_isIso _
  isEssentialMono_socle _ := isEssentialMono_of_isIso _
  kernel_head _ := ObjectProperty.prop_of_isZero _ (isZero_kernel_of_mono _)
  cokernel_socle _ := ObjectProperty.prop_of_isZero _ (isZero_cokernel_of_epi _)

/-! ### Labels -/

/-- An object isomorphic to some `L(ν)` with `ν ∈ S`. -/
private theorem factor_iff {X : C} :
    (ObjectProperty.ofObj fun nu : S => H.simple nu).isoClosure X ↔
      ∃ nu ∈ S, Nonempty (X ≅ H.simple nu) := by
  constructor
  · rintro ⟨_, ⟨nu⟩, e⟩
    exact ⟨nu, nu.property, e⟩
  · rintro ⟨nu, hnu, e⟩
    exact ⟨_, ObjectProperty.ofObj_apply _ (⟨nu, hnu⟩ : S), e⟩

theorem hasLabelsIn_mono (h : S ⊆ T) : H.HasLabelsIn S ≤ H.HasLabelsIn T :=
  ExactStructure.hasFiniteFlag_monotone _ fun _ hX => by
    obtain ⟨nu, hnu, e⟩ := H.factor_iff.mp hX
    exact H.factor_iff.mpr ⟨nu, h hnu, e⟩

theorem hasLabelsIn_simple (h : lam ∈ S) : H.HasLabelsIn S (H.simple lam) :=
  ExactStructure.le_hasFiniteFlag _ _ _ (H.factor_iff.mpr ⟨lam, h, ⟨Iso.refl _⟩⟩)

/-- The composition factors of `Δ(λ)` are `L(ν)` with `ν ≤ λ`. -/
theorem hasLabelsIn_standard : H.HasLabelsIn (Set.Iic lam) (H.standard lam) :=
  (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    (ExactStructure.abelian_conflation_of_epi (H.head lam))
    (H.hasLabelsIn_mono Set.Iio_subset_Iic_self _ (H.kernel_head lam))
    (H.hasLabelsIn_simple Set.self_mem_Iic)

/-- The composition factors of `∇(λ)` are `L(ν)` with `ν ≤ λ`. -/
theorem hasLabelsIn_costandard : H.HasLabelsIn (Set.Iic lam) (H.costandard lam) :=
  (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    (ExactStructure.abelian_conflation_of_mono (H.socle lam))
    (H.hasLabelsIn_simple Set.self_mem_Iic)
    (H.hasLabelsIn_mono Set.Iio_subset_Iic_self _ (H.cokernel_socle lam))

/-! ### Maps from standard and to costandard objects -/

/-- If `Δ(λ)` has a nonzero map to `M`, then `λ` is among the labels of `M`. -/
theorem mem_of_standard_hom_ne_zero (hM : H.HasLabelsIn S M) {f : H.standard lam ⟶ M}
    (hf : f ≠ 0) : lam ∈ S := by
  by_contra hlam
  refine hf (hM.induction_on (motive := fun Z => ∀ g : H.standard lam ⟶ Z, g = 0)
    (fun hZ g => hZ.eq_of_tgt g 0) ?_ f)
  intro R hR ih h₃ g
  obtain ⟨nu, hnu, ⟨e⟩⟩ := H.factor_iff.mp h₃
  have hR := (ExactStructure.abelian_conflation R).mp hR
  have := hR.mono_f
  have h : g ≫ R.g = 0 := by
    by_contra hne
    obtain ⟨i⟩ := ((H.isEssentialEpi_head lam).nonempty_iso_iff_exists_ne_zero (H.simple nu)).mpr
      ⟨(g ≫ R.g) ≫ e.hom, fun h => hne ((cancel_mono e.hom).mp (h.trans zero_comp.symm))⟩
    exact hlam (H.eq_of_iso i ▸ hnu)
  rw [← hR.exact.lift_f g h, ih (hR.exact.lift g h), zero_comp]

/-- If `M` has a nonzero map to `∇(λ)`, then `λ` is among the labels of `M`. -/
theorem mem_of_hom_costandard_ne_zero (hM : H.HasLabelsIn S M) {f : M ⟶ H.costandard lam}
    (hf : f ≠ 0) : lam ∈ S := by
  by_contra hlam
  refine hf (hM.hom_eq_zero (fun Z hZ g => ?_) f)
  obtain ⟨nu, hnu, ⟨e⟩⟩ := H.factor_iff.mp hZ
  by_contra hg
  have hg' : e.inv ≫ g ≠ 0 := fun h => hg ((cancel_epi e.inv).mp (h.trans comp_zero.symm))
  have := mono_of_ne_zero_from_simple hg'
  obtain ⟨p, hp, -⟩ := (H.isEssentialMono_socle lam).exists_comp_eq_of_mono _ hg'
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact Simple.not_isZero (H.simple lam)
      (IsZero.of_mono_eq_zero (H.socle lam) (hp.symm.trans zero_comp))
  have := isIso_of_hom_simple hp0
  exact hlam (H.eq_of_iso (asIso p) ▸ hnu)

/-- **`Hom(Δ(λ), ∇(μ)) = 0` for `λ ≠ μ`.** -/
theorem standard_hom_costandard_eq_zero (h : lam ≠ mu) (f : H.standard lam ⟶ H.costandard mu) :
    f = 0 := by
  by_contra hf
  exact h (le_antisymm (H.mem_of_standard_hom_ne_zero H.hasLabelsIn_costandard hf)
    (H.mem_of_hom_costandard_ne_zero H.hasLabelsIn_standard hf))

section Linear

variable (k : Type*) [CommRing k] [Linear k C]

variable (lam) in
/-- **`End(L(λ)) ≃ Hom(Δ(λ), ∇(λ))`**, by composition with the head of `Δ(λ)` and the socle of
`∇(λ)`. In particular `Hom(Δ(λ), ∇(λ))` is one-dimensional exactly when `End(L(λ))` is. -/
noncomputable def endSimpleEquiv :
    (H.simple lam ⟶ H.simple lam) ≃ₗ[k] (H.standard lam ⟶ H.costandard lam) :=
  LinearEquiv.ofBijective
    ((Linear.rightComp k _ (H.socle lam)).comp (Linear.leftComp k _ (H.head lam))) <| by
    constructor
    · intro a b h
      exact (cancel_epi (H.head lam)).mp ((cancel_mono (H.socle lam)).mp h)
    · intro f
      have h₁ : kernel.ι (H.head lam) ≫ f = 0 := by
        by_contra h
        exact lt_irrefl lam (H.mem_of_hom_costandard_ne_zero (H.kernel_head lam) h)
      have h₂ : f ≫ cokernel.π (H.socle lam) = 0 := by
        by_contra h
        exact lt_irrefl lam (H.mem_of_standard_hom_ne_zero (H.cokernel_socle lam) h)
      let g := Abelian.epiDesc (H.head lam) f h₁
      have hg : H.head lam ≫ g = f := Abelian.comp_epiDesc _ _ _
      have h₃ : g ≫ cokernel.π (H.socle lam) = 0 := by
        rw [← cancel_epi (H.head lam), ← Category.assoc, hg, h₂, comp_zero]
      refine ⟨Abelian.monoLift (H.socle lam) g h₃, ?_⟩
      change (H.head lam ≫ Abelian.monoLift (H.socle lam) g h₃) ≫ H.socle lam = f
      rw [Category.assoc, Abelian.monoLift_comp, hg]

@[simp]
theorem endSimpleEquiv_apply (f : H.simple lam ⟶ H.simple lam) :
    H.endSimpleEquiv lam k f = H.head lam ≫ f ≫ H.socle lam :=
  Category.assoc _ _ _

/-- `Hom(Δ(λ), M)` is finitely generated if `M` has finite length with composition factors `L(ν)`
and `End(L(λ))` is finitely generated. -/
theorem finite_standard_hom [IsNoetherianRing k] [Module.Finite k (H.simple lam ⟶ H.simple lam)]
    (hM : H.HasLabelsIn S M) : Module.Finite k (H.standard lam ⟶ M) := by
  refine hM.induction_on (motive := fun Z => Module.Finite k (H.standard lam ⟶ Z)) ?_ ?_
  · intro Z hZ
    have : Subsingleton (H.standard lam ⟶ Z) := ⟨fun f g => hZ.eq_of_tgt f g⟩
    infer_instance
  · intro R hR ih h₃
    have hR := (ExactStructure.abelian_conflation R).mp hR
    have := hR.mono_f
    obtain ⟨nu, -, ⟨e⟩⟩ := H.factor_iff.mp h₃
    have : Module.Finite k (H.standard lam ⟶ R.X₃) := by
      by_cases hnu : lam = nu
      · subst hnu
        refine Module.Finite.of_surjective
          ((Linear.leftComp k R.X₃ (H.head lam)).comp (Linear.rightComp k (H.simple lam) e.inv))
          fun f => ?_
        have h := (H.isEssentialEpi_head lam).kernel_ι_comp_eq_zero_of_simple (f ≫ e.hom)
        refine ⟨Abelian.epiDesc (H.head lam) _ h, ?_⟩
        change H.head lam ≫ Abelian.epiDesc (H.head lam) _ h ≫ e.inv = f
        rw [← Category.assoc, Abelian.comp_epiDesc, Category.assoc, e.hom_inv_id, Category.comp_id]
      · have : Subsingleton (H.standard lam ⟶ R.X₃) := subsingleton_of_forall_eq 0 fun f => by
          by_contra hf
          exact hnu (H.mem_of_standard_hom_ne_zero
            ((ExactStructure.abelian C).hasFiniteFlag _ |>.prop_of_iso e.symm
              (H.hasLabelsIn_simple (Set.mem_singleton nu))) hf)
        infer_instance
    let g := Linear.rightComp k (H.standard lam) R.g
    refine Module.Finite.of_exact (f := Linear.rightComp k (H.standard lam) R.f)
      (g := g.rangeRestrict) (fun a => ?_) g.surjective_rangeRestrict
    rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict, LinearMap.mem_ker]
    constructor
    · intro ha
      exact ⟨hR.exact.lift a ha, hR.exact.lift_f a ha⟩
    · rintro ⟨b, rfl⟩
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) R.zero).trans comp_zero)

end Linear

/-! ### First extensions -/

section Ext

private theorem shortExact_socle (mu : Λ) :
    (ShortComplex.mk (H.socle mu) (cokernel.π _) (cokernel.condition _)).ShortExact where
  exact := ShortComplex.exact_cokernel _

private theorem shortExact_head (lam : Λ) :
    (ShortComplex.mk (kernel.ι (H.head lam)) (H.head lam) (kernel.condition _)).ShortExact where
  exact := ShortComplex.exact_kernel _

variable [HasExt.{t} C]

private theorem exists_comp_extClass_eq
    (h : ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    (x : Ext.{t} (H.standard lam) (H.simple mu) 1) :
    ∃ f : H.standard lam ⟶ cokernel (H.socle mu),
      (Ext.mk₀ f).comp (H.shortExact_socle mu).extClass (zero_add 1) = x := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ (H.shortExact_socle mu) x (h _) (zero_add 1)
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  exact ⟨f, hy⟩

/-- If `Ext¹(Δ(λ), ∇(μ)) = 0`, then `Ext¹(Δ(λ), L(μ)) ≠ 0` implies `λ < μ`. -/
theorem lt_of_ext_standard_simple_ne_zero
    (h : ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    {x : Ext.{t} (H.standard lam) (H.simple mu) 1} (hx : x ≠ 0) : lam < mu := by
  obtain ⟨f, rfl⟩ := H.exists_comp_extClass_eq h x
  refine H.mem_of_standard_hom_ne_zero (H.cokernel_socle mu) (f := f) ?_
  rintro rfl
  simp at hx

/-- If `Ext¹(Δ(λ), ∇(μ)) = 0`, then `Ext¹(L(λ), ∇(μ)) ≠ 0` implies `μ < λ`. -/
theorem lt_of_ext_simple_costandard_ne_zero
    (h : ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    {x : Ext.{t} (H.simple lam) (H.costandard mu) 1} (hx : x ≠ 0) : mu < lam := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (H.shortExact_head lam) _ x (h _)
    (add_zero 1)
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  refine H.mem_of_hom_costandard_ne_zero (H.kernel_head lam) (f := f) ?_
  rintro rfl
  exact hx (hy.symm.trans (by simp))

/-- **`Ext¹(Δ(λ), M)` is finitely generated** for every `M` of finite length with composition
factors `L(ν)`, if `Ext¹(Δ(λ), ∇(ν)) = 0` for these `ν` and `End(L(λ))` is finitely generated. -/
theorem finite_ext_standard (k : Type*) [CommRing k] [Linear k C] [IsNoetherianRing k]
    [Module.Finite k (H.simple lam ⟶ H.simple lam)]
    (h : ∀ nu ∈ S, ∀ x : Ext.{t} (H.standard lam) (H.costandard nu) 1, x = 0)
    (hM : H.HasLabelsIn S M) : Module.Finite k (Ext.{t} (H.standard lam) M 1) := by
  refine hM.induction_on
    (motive := fun Z => Module.Finite k (Ext.{t} (H.standard lam) Z 1)) ?_ ?_
  · intro Z hZ
    have : Subsingleton (Ext.{t} (H.standard lam) Z 1) :=
      subsingleton_of_forall_eq 0 fun x => by
        rw [← x.comp_mk₀_id, hZ.eq_of_src (𝟙 Z) 0, Ext.mk₀_zero, Ext.comp_zero]
    infer_instance
  · intro R hR ih h₃
    have hR := (ExactStructure.abelian_conflation R).mp hR
    obtain ⟨nu, hnu, ⟨e⟩⟩ := H.factor_iff.mp h₃
    have : Module.Finite k (Ext.{t} (H.standard lam) (H.simple nu) 1) := by
      have := H.finite_standard_hom (lam := lam) k (H.cokernel_socle nu)
      refine Module.Finite.of_surjective
        ((Ext.postcompOfLinear (H.shortExact_socle nu).extClass k (H.standard lam)
          (zero_add 1)).comp (Ext.linearEquiv₀ (R := k)).symm.toLinearMap) fun x => ?_
      obtain ⟨f, hf⟩ := H.exists_comp_extClass_eq (h nu hnu) x
      exact ⟨f, hf⟩
    have : Module.Finite k (Ext.{t} (H.standard lam) R.X₃ 1) := by
      refine Module.Finite.of_surjective
        (Ext.postcompOfLinear (Ext.mk₀ e.inv) k (H.standard lam) (add_zero 1)) fun x =>
          ⟨x.comp (Ext.mk₀ e.hom) (add_zero 1), ?_⟩
      simp
    let g := Ext.postcompOfLinear (Ext.mk₀ R.g) k (H.standard lam) (add_zero 1)
    refine Module.Finite.of_exact
      (f := Ext.postcompOfLinear (Ext.mk₀ R.f) k (H.standard lam) (add_zero 1))
      (g := g.rangeRestrict) (fun a => ?_) g.surjective_rangeRestrict
    rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict, LinearMap.mem_ker]
    constructor
    · exact Ext.covariant_sequence_exact₂ _ hR a
    · rintro ⟨b, rfl⟩
      simp [g]

end Ext

end HighestWeightSystem

end TauCeti
