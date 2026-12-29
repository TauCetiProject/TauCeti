/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Module.ProjectiveCover.CompositionFactor
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.CategoryTheory.Abelian.SerreClass.Orthogonal
public import TauCeti.CategoryTheory.Injective.Envelope
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Category.ModuleCat.Images
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.CategoryTheory.Abelian.Injective.Envelope
import TauCeti.CategoryTheory.Abelian.SimpleDetection

/-!
# Support on a set of simple labels

For a family of labelled projective covers, the modules supported on a set of labels form
a Serre class. Membership excludes simple subquotients with labels outside the set. On modules
of finite length this says exactly that the Jordan–Hölder multiplicities outside the set vanish.
The support condition also allows induction on the permitted simple factors
for extension-closed properties containing zero.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

namespace LabelledCovers

/-- The Serre class of modules supported on `s`, tested by maps from the projective covers
outside `s`. This definition also applies to modules without a composition series. -/
abbrev supportedOn (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ D.P j).rightOrthogonal

/-- A module is supported on `s` if and only if the excluded projectives have no nonzero
maps to it. -/
theorem supportedOn_iff (s : Set I) (M : ModuleCat.{v} R) :
    D.supportedOn s M ↔ ∀ j, j ∉ s → ∀ f : D.P j ⟶ M, f = 0 := by
  rw [supportedOn, rightOrthogonal_ofObj_iff]
  exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j j.property⟩

/-- A label in the image of `f` lies below a maximal label there. A map from the
corresponding projective lifts to the source with nonzero composite through `f`. -/
theorem exists_maximal_ne_zero_to_image [Preorder I] {j : I} {M N : ModuleCat.{v} R}
    (f : M ⟶ N)
    (hj : ∃ g : D.P j ⟶ image f, g ≠ 0) :
    ∃ l, j ≤ l ∧ Maximal (fun k ↦ ∃ g : D.P k ⟶ image f, g ≠ 0) l ∧
      ∃ t : D.P l ⟶ M, t ≫ f ≠ 0 := by
  have : Finite I := D.finite
  obtain ⟨l, hjl, hl⟩ := Finite.exists_le_maximal
    (p := fun k ↦ ∃ b : D.P k ⟶ image f, b ≠ 0) (a := j) hj
  obtain ⟨b, hb⟩ := hl.prop
  obtain ⟨t, ht⟩ := Projective.factors b (factorThruImage f)
  refine ⟨l, hjl, hl, t, ?_⟩
  intro e
  apply hb
  apply zero_of_comp_mono (image.ι f)
  rw [← ht, Category.assoc, image.fac, e]

/-- A nonzero map from a covering projective detects a label in any support bound. -/
theorem mem_of_supportedOn_of_ne_zero {s : Set I} {M : ModuleCat.{v} R} {k : I}
    (hM : D.supportedOn s M) (f : D.P k ⟶ M) (hf : f ≠ 0) : k ∈ s := by
  by_contra hk
  exact hf ((D.supportedOn_iff s M).mp hM k hk f)

/-- The projected support edges of two module families generate a relation bounded by
a reflexive transitive relation `r` exactly when both families are supported on the preimages
of its principal lower sets. The labels need no order and `ρ` need not be injective. -/
theorem reflTransGen_map_le_iff_supportedOn {Λ : Type*} (F G : I → ModuleCat.{v} R)
    (ρ : I → Λ) (r : Λ → Λ → Prop) [Std.Refl r] [IsTrans Λ r] :
    Relation.ReflTransGen (Relation.Map (fun i j ↦
      (∃ f : D.P i ⟶ F j, f ≠ 0) ∨ ∃ f : D.P i ⟶ G j, f ≠ 0) ρ ρ) ≤ r ↔
      (∀ j, D.supportedOn {i | r (ρ i) (ρ j)} (F j)) ∧
      ∀ j, D.supportedOn {i | r (ρ i) (ρ j)} (G j) := by
  constructor
  · intro h
    constructor
    · exact fun j ↦ (D.supportedOn_iff _ _).mpr fun i hi f ↦
        Classical.byContradiction fun hf ↦ hi (h _ _ (.single ⟨i, j, .inl ⟨f, hf⟩, rfl, rfl⟩))
    · exact fun j ↦ (D.supportedOn_iff _ _).mpr fun i hi f ↦
        Classical.byContradiction fun hf ↦ hi (h _ _ (.single ⟨i, j, .inr ⟨f, hf⟩, rfl, rfl⟩))
  · rintro ⟨hF, hG⟩
    refine Relation.reflTransGen_le_of_le ?_
    rintro _ _ ⟨i, j, h, rfl, rfl⟩
    rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact D.mem_of_supportedOn_of_ne_zero (hF j) f hf
    · exact D.mem_of_supportedOn_of_ne_zero (hG j) f hf

/-- A module supported on `s` has no nonzero map to an essential extension of
a simple object with label outside `s`. -/
theorem hom_eq_zero_of_supportedOn {s : Set I} {M E : ModuleCat.{v} R} {j : I}
    {ι : D.L j ⟶ E} (hι : IsEssentialMono ι) (hM : D.supportedOn s M)
    (hj : j ∉ s) (f : M ⟶ E) : f = 0 := by
  by_contra hf
  obtain ⟨g, hg⟩ := hι.exists_ne_zero_of_epi (D.projection j) hf
  exact hj (D.mem_of_supportedOn_of_ne_zero hM g hg)

/-- Every module is supported on the full set of labels. -/
@[simp]
theorem supportedOn_univ : D.supportedOn Set.univ = ⊤ := by
  ext M
  simp [D.supportedOn_iff]

/-- The support test detects precisely the excluded simple subquotients, with no length bound. -/
theorem supportedOn_iff_forall_simple_subquotient (s : Set I) (M : ModuleCat.{v} R) :
    D.supportedOn s M ↔
      ∀ j, (∃ (N : Submodule R M) (q : N →ₗ[R] D.L j), Function.Surjective q) → j ∈ s := by
  rw [D.supportedOn_iff]
  apply forall_congr'
  intro j
  rw [(D.cover j).exists_surjective_from_submodule_iff_exists_ne_zero]
  constructor
  · rintro h ⟨f, hf⟩
    by_contra hj
    exact hf (congrArg ModuleCat.Hom.hom (h hj (ModuleCat.ofHom f)))
  · intro h hj f
    by_contra hf
    exact hj (h ⟨f.hom, fun e ↦ hf (ModuleCat.hom_ext e)⟩)

/-- Only zero modules are supported on the empty set, even without a length bound. -/
@[simp]
theorem supportedOn_empty : D.supportedOn ∅ = Limits.IsZero := by
  ext M
  constructor
  · intro h
    rw [ModuleCat.isZero_iff_subsingleton]
    by_contra! hM
    obtain ⟨i, g, hg⟩ := D.exists_range_not_le (⊥ : Submodule R M) bot_ne_top
    have hz : g = 0 := congrArg ModuleCat.Hom.hom
      ((D.supportedOn_iff ∅ M).1 h i (Set.notMem_empty i) (ModuleCat.ofHom g))
    exact hg (by simp [hz])
  · exact fun h ↦ (D.supportedOn_iff ∅ M).2 fun _ _ f ↦ h.eq_of_tgt f 0

/-- The support test on finite-length modules is a composition-factor criterion. -/
theorem supportedOn_iff_jordanHolderMultiplicity (s : Set I) (M : ModuleCat.{v} R)
    [IsNoetherian R M] [IsArtinian R M] :
    D.supportedOn s M ↔
      ∀ j, jordanHolderMultiplicity R M (D.L j) ≠ 0 → j ∈ s := by
  rw [D.supportedOn_iff_forall_simple_subquotient]
  apply forall_congr'
  intro j
  rw [jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule]

/-- For an epimorphism to a labelled simple, the kernel is supported on a set excluding
the quotient label precisely when that label occurs once and every other excluded label
has multiplicity zero. -/
theorem supportedOn_ker_iff_jordanHolderMultiplicity (i : I) {M : ModuleCat.{v} R}
    [IsNoetherian R M] [IsArtinian R M] (p : M ⟶ D.L i) [Epi p] {s : Set I}
    (hi : i ∉ s) :
    D.supportedOn s (ModuleCat.of R (LinearMap.ker p.hom)) ↔
      jordanHolderMultiplicity R M (D.L i) = 1 ∧
        ∀ j, j ∉ s → j ≠ i → jordanHolderMultiplicity R M (D.L j) = 0 := by
  let K := LinearMap.ker p.hom
  have hadd (j : I) : jordanHolderMultiplicity R M (D.L j) =
      jordanHolderMultiplicity R K (D.L j) + jordanHolderMultiplicity R (D.L i) (D.L j) :=
    jordanHolderMultiplicity_eq_add_of_exact K.subtype p.hom K.injective_subtype
      ((ModuleCat.epi_iff_surjective p).1 inferInstance) (LinearMap.exact_subtype_ker_map p.hom)
  have hoff (j : I) (hj : j ≠ i) :
      jordanHolderMultiplicity R M (D.L j) = jordanHolderMultiplicity R K (D.L j) := by
    rw [hadd, jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      ⟨fun e ↦ hj (D.distinct i j ⟨e.toModuleIso⟩).symm⟩, Nat.add_zero]
  rw [D.supportedOn_iff_jordanHolderMultiplicity, hadd i,
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl R _),
    Nat.add_eq_right]
  constructor
  · intro h
    refine ⟨not_ne_iff.mp (mt (h i) hi), fun j hs hj ↦ ?_⟩
    rw [hoff j hj]
    exact not_ne_iff.mp (mt (h j) hs)
  · rintro ⟨h, h'⟩ j hj
    by_contra hs
    by_cases he : j = i
    · subst j
      exact hj h
    · exact hj ((hoff j he).symm.trans (h' j hs he))

/-- The simple objects selected by the support condition recover the given set of labels. -/
@[simp]
theorem supportedOn_simple_iff (s : Set I) (i : I) : D.supportedOn s (D.L i) ↔ i ∈ s := by
  rw [D.supportedOn_iff]
  refine ⟨fun h ↦ Classical.byContradiction fun hi ↦ D.projection_ne_zero i (h i hi _), ?_⟩
  intro hi j hj f
  by_contra hf
  have hji := D.distinct j i ((D.nonempty_iso_simple_iff_exists_ne_zero j _).2 ⟨f, hf⟩)
  exact hj (hji.symm ▸ hi)

/-- If the image of a nonzero morphism is supported on `s`, then `s` contains the label
of any essential simple socle of its target. -/
theorem mem_of_supportedOn_range {M X : ModuleCat.{v} R} {i : I} {s : Set I}
    {ι : D.L i ⟶ M} (hι : IsEssentialMono ι) {f : X ⟶ M} (hf : f ≠ 0)
    (h : D.supportedOn s (ModuleCat.of R (LinearMap.range f.hom))) : i ∈ s := by
  obtain ⟨p, -, hp⟩ := hι.exists_comp_eq_of_mono _ (Limits.image_ne_zero_of_ne_zero hf)
  have := hp.mono
  exact (D.supportedOn_simple_iff s i).1
    ((D.supportedOn s).prop_of_mono (p ≫ (ModuleCat.imageIsoRange f).hom) h)

/-- The ordering of the support subcategories recovers inclusion of sets of labels. -/
@[simp]
theorem supportedOn_le_supportedOn_iff (s t : Set I) :
    D.supportedOn s ≤ D.supportedOn t ↔ s ⊆ t := by
  constructor
  · exact fun h i hi ↦ (D.supportedOn_simple_iff t i).1
      (h _ ((D.supportedOn_simple_iff s i).2 hi))
  · intro h M hM
    exact (D.supportedOn_iff t M).2 fun j hj ↦
      (D.supportedOn_iff s M).1 hM j (mt (@h j) hj)

/-- Intersecting allowed sets imposes both support conditions. -/
theorem supportedOn_inter (s t : Set I) :
    D.supportedOn (s ∩ t) = D.supportedOn s ⊓ D.supportedOn t := by
  ext M
  simp only [ObjectProperty.prop_inf_iff, D.supportedOn_iff_forall_simple_subquotient,
    Set.mem_inter_iff, forall_and]

section

variable {s : Set I} {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]

/-- Prove a property of a finite-length module by removing one labelled simple
quotient at a time, starting from the zero modules. -/
theorem induction_on_simple_quotient (P : ObjectProperty (ModuleCat.{v} R))
    (hz : ∀ X, IsZero X → P X)
    (hs : ∀ (S : ShortComplex (ModuleCat.{v} R)), S.ShortExact →
      ∀ j, (S.X₃ ≅ D.L j) → P S.X₁ → P S.X₂) : P M := by
  have hfin : IsFiniteLength R M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine M.induction_on_simple_quotient hfin P hz ?_
  intro S hS hsimple ih
  obtain ⟨j, ⟨e⟩⟩ := D.complete S.X₃
  exact hs S hS j e ih

/-- An extension-closed property containing zero can be checked on the allowed
simple labels of a finite-length module. -/
theorem prop_of_supportedOn (hM : D.supportedOn s M) (P : ObjectProperty (ModuleCat.{v} R))
    [P.ContainsZero] [P.IsClosedUnderExtensions]
    (h : ∀ i ∈ s, P (D.L i)) : P M := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  refine D.induction_on_simple_quotient (M := M) (fun X ↦ D.supportedOn s X → P X)
    (fun _ hX _ ↦ P.prop_of_isZero hX) ?_ hM
  intro S hS i e ih hs
  have := hS.mono_f
  have := hS.epi_g
  have hi := (D.supportedOn_simple_iff s i).mp
    ((D.supportedOn s).prop_of_iso e ((D.supportedOn s).prop_of_epi S.g hs))
  exact P.prop_X₂_of_shortExact hS (ih ((D.supportedOn s).prop_of_mono S.f hs))
    (P.prop_of_iso e.symm (h i hi))

end

end LabelledCovers

end TauCeti
