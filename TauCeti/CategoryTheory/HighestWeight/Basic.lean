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
public import TauCeti.CategoryTheory.Subobject.Length
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Labeling
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Length
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.OfObj

/-!
# Standard and costandard objects for a partially ordered set of simple objects

Let `L(λ)` be pairwise nonisomorphic simple objects of an abelian category, with labels in a
partially ordered set. A *highest weight system* consists of an object `Δ(λ)` with head `L(λ)` and
an object `∇(λ)` with socle `L(λ)` for every `λ`, such that all other composition factors of `Δ(λ)`
and `∇(λ)` are of the form `L(ν)` with `ν < λ`. Weyl modules and dual Weyl modules are the main
example. The set of labels can be infinite, and the category need not have enough projectives.

From these conditions alone, `Hom(Δ(λ), ∇(μ)) = 0` for `λ ≠ μ`, and `Hom(Δ(λ), ∇(λ))` is
`End(L(λ))`. If also `Ext¹(Δ(λ), ∇(μ)) = 0`, then `Ext¹(Δ(λ), L(μ)) ≠ 0` implies `λ < μ`.

Let the category be linear over a commutative ring `k`, let `End(L(λ))` be a Noetherian `k`-module,
and let `M` have finite length with composition factors `L(ν)`, `ν ∈ S`. Then `Hom(Δ(λ), M)` and
`Hom(M, ∇(λ))` are Noetherian `k`-modules. So is `Ext¹(Δ(λ), M)` if `Ext¹(Δ(λ), ∇(ν))` is Noetherian
for all `ν ∈ S`, for example zero, and `Ext¹(M, ∇(λ))` if `Ext¹(Δ(ν), ∇(λ))` is Noetherian for all
`ν ∈ S`. Over a field these are finite-dimensional vector spaces.

## Main definitions

* `TauCeti.HighestWeightSystem`: the data above.
* `TauCeti.HighestWeightSystem.ofSimple`: the system with `Δ(λ) = ∇(λ) = L(λ)`.
* `TauCeti.HighestWeightSystem.HasLabelsIn`: finite filtrations with factors `L(ν)`, `ν ∈ S`.

## Main results

* `TauCeti.HighestWeightSystem.standard_hom_costandard_eq_zero`: `Hom(Δ(λ), ∇(μ)) = 0` for `λ ≠ μ`.
* `TauCeti.HighestWeightSystem.hasLabelsIn_simple_iff`: `L(λ)` has labels in `S` exactly when
  `λ ∈ S`.
* `TauCeti.HighestWeightSystem.hasLabelsIn_of_mono` and
  `TauCeti.HighestWeightSystem.HasLabelsIn.length_ne_top`: objects with labels in `S` are closed
  under subobjects and have finite length.
* `TauCeti.HighestWeightSystem.exists_finite_labels`: an object with labels in `S` has labels in a
  finite subset of `S`.
* `TauCeti.HighestWeightSystem.exists_hom_simple_ne_zero`: a nonzero map to an object with labels in
  `S` gives a nonzero map to some `L(ν)` with `ν ∈ S`.
* `TauCeti.HighestWeightSystem.endSimpleEquiv`: `End(L(λ)) ≃ Hom(Δ(λ), ∇(λ))`.
* `TauCeti.HighestWeightSystem.lt_of_ext_standard_simple_ne_zero`: `Ext¹(Δ(λ), L(μ)) ≠ 0` implies
  `λ < μ`, if `Ext¹(Δ(λ), ∇(μ)) = 0`.
* `TauCeti.HighestWeightSystem.lt_of_ext_simple_costandard_ne_zero`: `Ext¹(L(λ), ∇(μ)) ≠ 0` implies
  `μ < λ`, if `Ext¹(Δ(λ), ∇(μ)) = 0`.
* `TauCeti.HighestWeightSystem.isNoetherian_standard_hom`,
  `TauCeti.HighestWeightSystem.isNoetherian_hom_costandard`,
  `TauCeti.HighestWeightSystem.isNoetherian_ext_standard` and
  `TauCeti.HighestWeightSystem.isNoetherian_ext_costandard`: under the hypotheses above,
  `Hom(Δ(λ), M)`, `Hom(M, ∇(λ))`, `Ext¹(Δ(λ), M)` and `Ext¹(M, ∇(λ))` are Noetherian modules.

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
composition factors are `L(ν)` with `ν < λ`.

This differs from a highest weight category in the sense of Cline, Parshall and Scott, and neither
notion contains the other. Their definition asks that every simple object is isomorphic to some
`L(λ)`, that the poset is interval-finite, and that `L(λ)` has an injective envelope with a
filtration by `∇(λ)` and objects `∇(μ)` with `μ > λ`. None of this is assumed here, and neither is
the vanishing of `Ext¹(Δ(λ), ∇(μ))`. On the other hand, here `Δ(λ)` is part of the data, and `Δ(λ)`
and `∇(λ)` have finite length. Their definition gives only the objects `∇(λ)`, which can have
infinite length. -/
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
  /-- The object `L(λ)` is simple. -/
  simple_simple (lam : Λ) : Simple (simple lam)
  /-- The objects `L(λ)` are pairwise nonisomorphic. -/
  eq_of_iso {lam mu : Λ} (e : simple lam ≅ simple mu) : lam = mu
  /-- The projection `Δ(λ) ⟶ L(λ)` is an essential epimorphism, so `L(λ)` is the head of `Δ(λ)`. -/
  isEssentialEpi_head (lam : Λ) : IsEssentialEpi (head lam)
  /-- The inclusion `L(λ) ⟶ ∇(λ)` is an essential monomorphism, so `L(λ)` is the socle of
  `∇(λ)`. -/
  isEssentialMono_socle (lam : Λ) : IsEssentialMono (socle lam)
  /-- The radical of `Δ(λ)` has composition factors `L(ν)` with `ν < λ`. -/
  hasFiniteFlag_kernel_head (lam : Λ) : (ExactStructure.abelian C).hasFiniteFlag
    (ObjectProperty.ofObj fun nu : Set.Iio lam => simple nu).isoClosure (kernel (head lam))
  /-- The quotient of `∇(λ)` by its socle has composition factors `L(ν)` with `ν < λ`. -/
  hasFiniteFlag_cokernel_socle (lam : Λ) : (ExactStructure.abelian C).hasFiniteFlag
    (ObjectProperty.ofObj fun nu : Set.Iio lam => simple nu).isoClosure (cokernel (socle lam))

namespace HighestWeightSystem

variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [PartialOrder Λ]
  (H : HighestWeightSystem C Λ) {S T : Set Λ} {M N : C} {lam mu : Λ}

attribute [instance] simple_simple

instance : Epi (H.head lam) := (H.isEssentialEpi_head lam).epi

instance : Mono (H.socle lam) := (H.isEssentialMono_socle lam).mono

/-- The projection of `Δ(λ)` onto its head is nonzero. -/
theorem head_ne_zero (lam : Λ) : H.head lam ≠ 0 := fun h =>
  Simple.not_isZero (H.simple lam) (IsZero.of_epi_eq_zero _ h)

/-- The inclusion of the socle of `∇(λ)` is nonzero. -/
theorem socle_ne_zero (lam : Λ) : H.socle lam ≠ 0 := fun h =>
  Simple.not_isZero (H.simple lam) (IsZero.of_mono_eq_zero _ h)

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
  hasFiniteFlag_kernel_head _ := ObjectProperty.prop_of_isZero _ (isZero_kernel_of_mono _)
  hasFiniteFlag_cokernel_socle _ := ObjectProperty.prop_of_isZero _ (isZero_cokernel_of_epi _)

/-! ### Labels -/

/-- An object with labels in `S` has labels in every larger set `T`. -/
theorem hasLabelsIn_mono (h : S ⊆ T) : H.HasLabelsIn S ≤ H.HasLabelsIn T :=
  ExactStructure.hasFiniteFlag_monotone _ fun _ hX => by
    obtain ⟨nu, hnu, e⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hX
    exact (ObjectProperty.isoClosure_ofObj_subtype_iff _).mpr ⟨nu, h hnu, e⟩

/-- The object `L(λ)` has labels in every set that contains `λ`. -/
theorem hasLabelsIn_simple (h : lam ∈ S) : H.HasLabelsIn S (H.simple lam) :=
  ExactStructure.hasFiniteFlag.of_label _ (fun nu : S => H.simple nu) ⟨lam, h⟩

/-- The composition factors of `Δ(λ)` are `L(ν)` with `ν ≤ λ`. -/
theorem hasLabelsIn_standard : H.HasLabelsIn (Set.Iic lam) (H.standard lam) :=
  (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    (ExactStructure.abelian_conflation_of_epi (H.head lam))
    (H.hasLabelsIn_mono Set.Iio_subset_Iic_self _ (H.hasFiniteFlag_kernel_head lam))
    (H.hasLabelsIn_simple Set.self_mem_Iic)

/-- The composition factors of `∇(λ)` are `L(ν)` with `ν ≤ λ`. -/
theorem hasLabelsIn_costandard : H.HasLabelsIn (Set.Iic lam) (H.costandard lam) :=
  (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    (ExactStructure.abelian_conflation_of_mono (H.socle lam))
    (H.hasLabelsIn_simple Set.self_mem_Iic)
    (H.hasLabelsIn_mono Set.Iio_subset_Iic_self _ (H.hasFiniteFlag_cokernel_socle lam))

/-- The objects with composition factors `L(ν)`, `ν ∈ S`, are closed under subobjects. -/
theorem hasLabelsIn_of_mono (hM : H.HasLabelsIn S M) (i : N ⟶ M) [Mono i] :
    H.HasLabelsIn S N := by
  refine hM.induction_on (motive := fun Z => ∀ (N : C) (i : N ⟶ Z) [Mono i], H.HasLabelsIn S N)
    (fun hZ N i _ => ObjectProperty.prop_of_isZero _ (IsZero.of_mono i hZ)) ?_ N i
  intro R hR ih h₃ N i _
  have hR := (ExactStructure.abelian_conflation R).mp hR
  have := hR.mono_f
  have lift {Z : C} (j : Z ⟶ R.X₂) [Mono j] (hj : j ≫ R.g = 0) : H.HasLabelsIn S Z := by
    have : Mono (hR.exact.lift j hj) := mono_of_mono_fac (hR.exact.lift_f j hj)
    exact ih Z (hR.exact.lift j hj)
  by_cases h : i ≫ R.g = 0
  · exact lift i h
  · obtain ⟨_, ⟨nu⟩, ⟨e⟩⟩ := h₃
    have he : (i ≫ R.g) ≫ e.hom ≠ 0 :=
      fun h' => h ((cancel_mono e.hom).mp (h'.trans zero_comp.symm))
    have := epi_of_ne_zero_to_simple he
    refine (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
      (ExactStructure.abelian_conflation_of_epi ((i ≫ R.g) ≫ e.hom))
      (lift (kernel.ι ((i ≫ R.g) ≫ e.hom) ≫ i) ?_) (H.hasLabelsIn_simple nu.property)
    refine (cancel_mono e.hom).mp ?_
    simpa only [Category.assoc, zero_comp] using kernel.condition ((i ≫ R.g) ≫ e.hom)

/-- An object with composition factors `L(ν)`, `ν ∈ S`, has finite length. -/
theorem HasLabelsIn.length_ne_top (hM : H.HasLabelsIn S M) : length M ≠ ⊤ :=
  hM.length_ne_top_of_simple fun _ hX => by
    obtain ⟨_, ⟨nu⟩, ⟨e⟩⟩ := hX
    exact Simple.of_iso e

/-- An object with composition factors `L(ν)`, `ν ∈ S`, has labels in a finite subset of `S`. -/
theorem exists_finite_labels (hM : H.HasLabelsIn S M) :
    ∃ T ⊆ S, T.Finite ∧ H.HasLabelsIn T M := by
  obtain ⟨n, ⟨F⟩⟩ := (ExactStructure.prop_hasFiniteFlag_iff _ _ _).mp hM
  obtain ⟨l, hl⟩ := F.exists_labeling
  let a : Fin n → Λ := fun i => l i
  refine ⟨Set.range a, Set.range_subset_iff.mpr fun i => (l i).property, Set.finite_range a, ?_⟩
  have ha : F.IsLabeling (fun nu : Set.range a => H.simple nu) (Set.rangeFactorization a) :=
    (F.isLabeling_iff _ _).mpr fun i => (F.isLabeling_iff _ _).mp hl i
  exact ha.hasFiniteFlag

/-- A nonzero map to an object with composition factors `L(ν)`, `ν ∈ S`, gives a nonzero map to
one of these `L(ν)`. -/
theorem exists_hom_simple_ne_zero (hN : H.HasLabelsIn S N) {f : M ⟶ N} (hf : f ≠ 0) :
    ∃ nu ∈ S, ∃ g : M ⟶ H.simple nu, g ≠ 0 := by
  by_contra! h
  refine hf (hN.hom_eq_zero_of_tgt (fun Z hZ g => ?_) f)
  obtain ⟨_, ⟨nu⟩, ⟨e⟩⟩ := hZ
  rw [← cancel_mono e.hom, zero_comp]
  exact h nu nu.property _

/-! ### Maps from standard and to costandard objects -/

/-- If `Δ(λ)` has a nonzero map to `M`, then `λ` is among the labels of `M`. -/
theorem mem_of_standard_hom_ne_zero (hM : H.HasLabelsIn S M) {f : H.standard lam ⟶ M}
    (hf : f ≠ 0) : lam ∈ S := by
  by_contra hlam
  refine hf (hM.hom_eq_zero_of_tgt (fun Z hZ g => ?_) f)
  obtain ⟨nu, hnu, ⟨e⟩⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hZ
  by_contra hg
  obtain ⟨i⟩ := ((H.isEssentialEpi_head lam).nonempty_iso_iff_exists_ne_zero (H.simple nu)).mpr
    ⟨g ≫ e.hom, fun h => hg ((cancel_mono e.hom).mp (h.trans zero_comp.symm))⟩
  exact hlam (H.eq_of_iso i ▸ hnu)

/-- The object `L(λ)` has a finite filtration with factors `L(ν)`, `ν ∈ S`, exactly when `λ ∈ S`. -/
@[simp]
theorem hasLabelsIn_simple_iff : H.HasLabelsIn S (H.simple lam) ↔ lam ∈ S :=
  ⟨fun h => H.mem_of_standard_hom_ne_zero h (H.head_ne_zero lam), H.hasLabelsIn_simple⟩

/-- If `M` has a nonzero map to `∇(λ)`, then `λ` is among the labels of `M`. -/
theorem mem_of_hom_costandard_ne_zero (hM : H.HasLabelsIn S M) {f : M ⟶ H.costandard lam}
    (hf : f ≠ 0) : lam ∈ S := by
  by_contra hlam
  refine hf (hM.hom_eq_zero (fun Z hZ g => ?_) f)
  obtain ⟨nu, hnu, ⟨e⟩⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hZ
  rw [← cancel_epi e.inv, comp_zero]
  exact (H.isEssentialMono_socle lam).hom_eq_zero_of_not_iso
    (fun ⟨i⟩ => hlam (H.eq_of_iso i ▸ hnu)) _

/-- **`Hom(Δ(λ), ∇(μ)) = 0` for `λ ≠ μ`.** -/
theorem standard_hom_costandard_eq_zero (h : lam ≠ mu) (f : H.standard lam ⟶ H.costandard mu) :
    f = 0 := by
  by_contra hf
  exact h (le_antisymm (H.mem_of_standard_hom_ne_zero H.hasLabelsIn_costandard hf)
    (H.mem_of_hom_costandard_ne_zero H.hasLabelsIn_standard hf))

section Linear

section Semiring

variable (k : Type*) [Semiring k] [Linear k C]

variable (lam) in
/-- **`End(L(λ)) ≃ Hom(Δ(λ), ∇(λ))`**, by composition with the head of `Δ(λ)` and the socle of
`∇(λ)`. In particular `Hom(Δ(λ), ∇(λ))` is one-dimensional exactly when `End(L(λ))` is. -/
noncomputable def endSimpleEquiv :
    (H.simple lam ⟶ H.simple lam) ≃ₗ[k] (H.standard lam ⟶ H.costandard lam) :=
  LinearEquiv.ofBijective
    ((Linear.rightComp k _ (H.socle lam)).comp (Linear.leftComp k _ (H.head lam))) <| by
    constructor
    · intro a b h
      simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply] at h
      exact (cancel_epi (H.head lam)).mp ((cancel_mono (H.socle lam)).mp h)
    · intro f
      have h₁ : kernel.ι (H.head lam) ≫ f = 0 := by
        by_contra h
        exact lt_irrefl lam (H.mem_of_hom_costandard_ne_zero (H.hasFiniteFlag_kernel_head lam) h)
      let g := Abelian.epiDesc (H.head lam) f h₁
      have hg : H.head lam ≫ g = f := Abelian.comp_epiDesc _ _ _
      have h₂ : g ≫ cokernel.π (H.socle lam) = 0 :=
        (H.isEssentialMono_socle lam).comp_cokernel_π_eq_zero_of_simple g
      refine ⟨Abelian.monoLift (H.socle lam) g h₂, ?_⟩
      rw [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc,
        Abelian.monoLift_comp, hg]

@[simp]
theorem endSimpleEquiv_apply (f : H.simple lam ⟶ H.simple lam) :
    H.endSimpleEquiv lam k f = H.head lam ≫ f ≫ H.socle lam :=
  (LinearEquiv.ofBijective_apply _ _).trans <| by
    rw [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]

end Semiring

variable (k : Type*) [CommRing k] [Linear k C]

private theorem isNoetherian_standard_hom_simple [IsNoetherian k (H.simple lam ⟶ H.simple lam)] :
    IsNoetherian k (H.standard lam ⟶ H.simple mu) := by
  by_cases h : lam = mu
  · subst h
    refine isNoetherian_of_surjective (Linear.leftComp k (H.simple lam) (H.head lam))
      (LinearMap.range_eq_top.mpr fun f => ?_)
    have hf := (H.isEssentialEpi_head lam).kernel_ι_comp_eq_zero_of_simple f
    exact ⟨Abelian.epiDesc _ f hf, by rw [Linear.leftComp_apply, Abelian.comp_epiDesc]⟩
  · have : Subsingleton (H.standard lam ⟶ H.simple mu) := subsingleton_of_forall_eq 0 fun f => by
      by_contra hf
      exact h (H.mem_of_standard_hom_ne_zero (H.hasLabelsIn_simple (Set.mem_singleton mu)) hf)
    infer_instance

private theorem isNoetherian_simple_hom_costandard
    [IsNoetherian k (H.simple lam ⟶ H.simple lam)] :
    IsNoetherian k (H.simple mu ⟶ H.costandard lam) := by
  by_cases h : lam = mu
  · subst h
    refine isNoetherian_of_surjective (Linear.rightComp k (H.simple lam) (H.socle lam))
      (LinearMap.range_eq_top.mpr fun f => ?_)
    have hf := (H.isEssentialMono_socle lam).comp_cokernel_π_eq_zero_of_simple f
    exact ⟨Abelian.monoLift _ f hf, by rw [Linear.rightComp_apply, Abelian.monoLift_comp]⟩
  · have : Subsingleton (H.simple mu ⟶ H.costandard lam) := subsingleton_of_forall_eq 0 fun f => by
      by_contra hf
      exact h (H.mem_of_hom_costandard_ne_zero (H.hasLabelsIn_simple (Set.mem_singleton mu)) hf)
    infer_instance

/-- `Hom(Δ(λ), M)` is a Noetherian `k`-module if `M` has finite length with composition factors
`L(ν)` and `End(L(λ))` is a Noetherian `k`-module. -/
theorem isNoetherian_standard_hom [IsNoetherian k (H.simple lam ⟶ H.simple lam)]
    (hM : H.HasLabelsIn S M) : IsNoetherian k (H.standard lam ⟶ M) := by
  have := HasExt.standard C
  have : IsNoetherian k (Ext (H.standard lam) M 0) :=
    hM.isNoetherian_ext_of_tgt k fun W hW => by
      obtain ⟨nu, -, ⟨e⟩⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hW
      have := H.isNoetherian_standard_hom_simple k (lam := lam) (mu := nu)
      exact isNoetherian_of_linearEquiv
        ((Linear.homCongr k (Iso.refl _) e.symm).trans Ext.linearEquiv₀.symm)
  exact isNoetherian_of_linearEquiv (Ext.linearEquiv₀ (R := k))

/-- `Hom(M, ∇(λ))` is a Noetherian `k`-module if `M` has finite length with composition factors
`L(ν)` and `End(L(λ))` is a Noetherian `k`-module. -/
theorem isNoetherian_hom_costandard [IsNoetherian k (H.simple lam ⟶ H.simple lam)]
    (hM : H.HasLabelsIn S M) : IsNoetherian k (M ⟶ H.costandard lam) := by
  have := HasExt.standard C
  have : IsNoetherian k (Ext M (H.costandard lam) 0) :=
    hM.isNoetherian_ext_of_src k fun W hW => by
      obtain ⟨nu, -, ⟨e⟩⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hW
      have := H.isNoetherian_simple_hom_costandard k (lam := lam) (mu := nu)
      exact isNoetherian_of_linearEquiv
        ((Linear.homCongr k e.symm (Iso.refl _)).trans Ext.linearEquiv₀.symm)
  exact isNoetherian_of_linearEquiv (Ext.linearEquiv₀ (R := k))

end Linear

/-! ### First extensions -/

section Ext

variable [HasExt.{t} C]

/-- If `Ext¹(Δ(λ), ∇(μ)) = 0`, then `Ext¹(Δ(λ), L(μ)) ≠ 0` implies `λ < μ`. -/
theorem lt_of_ext_standard_simple_ne_zero
    (h : ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    {x : Ext.{t} (H.standard lam) (H.simple mu) 1} (hx : x ≠ 0) : lam < mu := by
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _
    (S := .mk _ _ (cokernel.condition (H.socle mu))) (cokernelSequence_shortExact _) x (h _)
    (zero_add 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  refine H.mem_of_standard_hom_ne_zero (H.hasFiniteFlag_cokernel_socle mu) (f := f) ?_
  rintro rfl
  simp at hx

/-- If `Ext¹(Δ(λ), ∇(μ)) = 0`, then `Ext¹(L(λ), ∇(μ)) ≠ 0` implies `μ < λ`. -/
theorem lt_of_ext_simple_costandard_ne_zero
    (h : ∀ x : Ext.{t} (H.standard lam) (H.costandard mu) 1, x = 0)
    {x : Ext.{t} (H.simple lam) (H.costandard mu) 1} (hx : x ≠ 0) : mu < lam := by
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃
    (S := .mk _ _ (kernel.condition (H.head lam))) (kernelSequence_shortExact _) _ x (h _)
    (add_zero 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  refine H.mem_of_hom_costandard_ne_zero (H.hasFiniteFlag_kernel_head lam) (f := f) ?_
  rintro rfl
  simp at hx

variable (k : Type*) [CommRing k] [Linear k C] [IsNoetherian k (H.simple lam ⟶ H.simple lam)]

/-- **`Ext¹(Δ(λ), M)` is a Noetherian `k`-module** for every `M` of finite length with composition
factors `L(ν)`, if `End(L(λ))` and `Ext¹(Δ(λ), ∇(ν))` for these `ν` are Noetherian `k`-modules. The
second condition holds in particular if `Ext¹(Δ(λ), ∇(ν)) = 0`. -/
theorem isNoetherian_ext_standard
    (h : ∀ nu ∈ S, IsNoetherian k (Ext.{t} (H.standard lam) (H.costandard nu) 1))
    (hM : H.HasLabelsIn S M) : IsNoetherian k (Ext.{t} (H.standard lam) M 1) :=
  hM.isNoetherian_ext_of_tgt k fun W hW => by
    obtain ⟨nu, hnu, ⟨e⟩⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hW
    -- `Hom(Δ(λ), ∇(ν) / L(ν)) ⟶ Ext¹(Δ(λ), L(ν)) ⟶ Ext¹(Δ(λ), ∇(ν))` is exact.
    have := H.isNoetherian_standard_hom (lam := lam) k (H.hasFiniteFlag_cokernel_socle nu)
    have : IsNoetherian k (Ext.{t} (H.standard lam) (cokernel (H.socle nu)) 0) :=
      isNoetherian_of_linearEquiv Ext.linearEquiv₀.symm
    have := h nu hnu
    have : IsNoetherian k (Ext.{t} (H.standard lam) (H.simple nu) 1) :=
      isNoetherian_of_range_eq_ker _ _ (exact_postcompOfLinear₁ k
        (S := .mk _ _ (cokernel.condition (H.socle nu))) (cokernelSequence_shortExact _)
        (H.standard lam) 0 1 rfl).linearMap_ker_eq.symm
    exact isNoetherian_of_linearEquiv (extLinearEquivOfIso k (Iso.refl _) e.symm 1)

/-- **`Ext¹(M, ∇(λ))` is a Noetherian `k`-module** for every `M` of finite length with composition
factors `L(ν)`, if `End(L(λ))` and `Ext¹(Δ(ν), ∇(λ))` for these `ν` are Noetherian `k`-modules. The
second condition holds in particular if `Ext¹(Δ(ν), ∇(λ)) = 0`. -/
theorem isNoetherian_ext_costandard
    (h : ∀ nu ∈ S, IsNoetherian k (Ext.{t} (H.standard nu) (H.costandard lam) 1))
    (hM : H.HasLabelsIn S M) : IsNoetherian k (Ext.{t} M (H.costandard lam) 1) :=
  hM.isNoetherian_ext_of_src k fun W hW => by
    obtain ⟨nu, hnu, ⟨e⟩⟩ := (ObjectProperty.isoClosure_ofObj_subtype_iff _).mp hW
    -- `Hom(rad Δ(ν), ∇(λ)) ⟶ Ext¹(L(ν), ∇(λ)) ⟶ Ext¹(Δ(ν), ∇(λ))` is exact.
    have := H.isNoetherian_hom_costandard (lam := lam) k (H.hasFiniteFlag_kernel_head nu)
    have : IsNoetherian k (Ext.{t} (kernel (H.head nu)) (H.costandard lam) 0) :=
      isNoetherian_of_linearEquiv Ext.linearEquiv₀.symm
    have := h nu hnu
    have : IsNoetherian k (Ext.{t} (H.simple nu) (H.costandard lam) 1) :=
      isNoetherian_of_range_eq_ker _ _ (exact_precompOfLinear₃ k
        (S := .mk _ _ (kernel.condition (H.head nu))) (kernelSequence_shortExact _)
        (H.costandard lam) 0 1 rfl).linearMap_ker_eq.symm
    exact isNoetherian_of_linearEquiv (extLinearEquivOfIso k e.symm (Iso.refl _) 1)

end Ext

end HighestWeightSystem

end TauCeti
