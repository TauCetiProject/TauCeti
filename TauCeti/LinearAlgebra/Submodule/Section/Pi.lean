/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.Submodule.Section.Basic

/-!
# Products of submodule sections

Pairing commutes with products. The coordinate projections identify the factor of
a product with the product of the factors, naturally in maps of sections.

The comparisons use arbitrary products of left modules. In particular neither
finiteness of the index type nor commutativity of the ring is required.
-/

public section

namespace Submodule.Section

section Semiring

variable {ι R : Type*} [Semiring R]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  (B D : ∀ i, Section R (M i))

/-- The section obtained by taking products of the two endpoints. -/
def pi : Section R (∀ i, M i) where
  fst := Submodule.pi Set.univ fun i ↦ (B i).fst
  snd := Submodule.pi Set.univ fun i ↦ (B i).snd
  fst_le_snd := pi_mono fun i _ ↦ (B i).fst_le_snd

-- Keep the endpoints folded in implicit quotient arguments so that the representative
-- lemmas below apply before simplification changes the type of the representative.
/-- The lower endpoint imposes the lower condition in every coordinate. -/
theorem pi_fst : (pi B).fst = Submodule.pi Set.univ (fun i ↦ (B i).fst) := (rfl)

/-- The upper endpoint imposes the upper condition in every coordinate. -/
theorem pi_snd : (pi B).snd = Submodule.pi Set.univ (fun i ↦ (B i).snd) := (rfl)

theorem mem_pi_fst {x : ∀ i, M i} :
    x ∈ (pi B).fst ↔ ∀ i, x i ∈ (B i).fst :=
  ⟨fun h i ↦ h i trivial, fun h i _ ↦ h i⟩

theorem mem_pi_snd {x : ∀ i, M i} :
    x ∈ (pi B).snd ↔ ∀ i, x i ∈ (B i).snd :=
  ⟨fun h i ↦ h i trivial, fun h i _ ↦ h i⟩

/-- Each coordinate projection respects both endpoints of the product. -/
theorem mapsTo_proj (i : ι) : (pi B).MapsTo (B i) (LinearMap.proj i) :=
  mapsTo_iff.mpr ⟨fun _ hx ↦ (mem_pi_fst B).mp hx i, fun _ hx ↦ (mem_pi_snd B).mp hx i⟩

/-- Pairing products of sections amounts to pairing in every coordinate. -/
theorem pair_pi : (pi B).pair (pi D) = pi (fun i ↦ (B i).pair (D i)) := by
  apply NonemptyInterval.toProd_injective
  apply Prod.ext
  · apply le_antisymm
    · exact fun _ hx i _ ↦ ((mapsTo_proj B i).pair (mapsTo_proj D i)).fst_le hx
    · intro x hx
      choose u hu v hv e using fun i ↦ mem_pair_fst.mp (hx i trivial)
      exact mem_pair_fst.mpr ⟨u, ⟨fun i _ ↦ (hu i).1, fun i _ ↦ (hu i).2⟩,
        v, ⟨fun i _ ↦ (hv i).1, fun i _ ↦ (hv i).2⟩, funext e⟩
  · ext x
    rw [mem_pair_snd, mem_pi_snd, mem_pi_snd, mem_pi_snd]
    simp only [mem_pair_snd, forall_and]

/-- A family of maps of sections acts coordinatewise on the products. -/
theorem MapsTo.piMap {B : ∀ i, Section R (M i)} {C : ∀ i, Section R (N i)}
    {f : ∀ i, M i →ₗ[R] N i} (h : ∀ i, (B i).MapsTo (C i) (f i)) :
    (pi B).MapsTo (pi C) (LinearMap.piMap f) :=
  mapsTo_iff.mpr ⟨fun _ hx i hi ↦ (h i).fst_le (hx i hi),
    fun _ hx i hi ↦ (h i).snd_le (hx i hi)⟩

end Semiring

variable {ι R : Type*} [Ring R]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  (B D : ∀ i, Section R (M i))

-- Work with any presentation of the product so that the paired comparison can use the
-- original projections directly, avoiding a cast in its computation rule.
private theorem factorMap_proj_bijective {S : Section R (∀ i, M i)} (hS : S = pi B)
    (h : ∀ i, S.MapsTo (B i) (LinearMap.proj i)) :
    Function.Bijective (LinearMap.pi fun i ↦ (h i).factorMap) := by
  subst S
  constructor
  · intro x y he
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective _ y
    apply (Subquotient.mk_eq_mk_iff u v).mpr
    intro i _
    have hi := congrFun he i
    simp only [LinearMap.pi_apply, MapsTo.factorMap_mk, Subquotient.mk_eq_mk_iff] at hi
    exact hi
  · intro y
    choose x hx using fun i ↦ Quotient.mk_surjective _ (y i)
    refine ⟨Quotient.mk (⟨fun i ↦ (x i).val,
        (mem_pi_snd B).mpr fun i ↦ (x i).property⟩ : (pi B).snd), ?_⟩
    funext i
    rw [LinearMap.pi_apply, MapsTo.factorMap_mk]
    exact hx i

/-- The projections identify the factor of a product with the product of its factors. -/
noncomputable def piFactorEquiv : (pi B).Factor ≃ₗ[R] ∀ i, (B i).Factor :=
  LinearEquiv.ofBijective _ (factorMap_proj_bijective B rfl (mapsTo_proj B))

/-- Each component is induced by the corresponding coordinate projection. -/
theorem piFactorEquiv_apply (x : (pi B).Factor) (i : ι) :
    piFactorEquiv B x i = (mapsTo_proj B i).factorMap x := by
  simp only [piFactorEquiv, LinearEquiv.ofBijective_apply, LinearMap.pi_apply]

/-- On representatives the product comparison takes classes coordinatewise. -/
@[simp]
theorem piFactorEquiv_apply_mk (x : (pi B).snd) (i : ι) :
    piFactorEquiv B (Quotient.mk x) i =
      Quotient.mk (⟨x.val i, (mem_pi_snd B).mp x.property i⟩ : (B i).snd) := by
  simp only [piFactorEquiv_apply, MapsTo.factorMap_mk, LinearMap.proj_apply]

/-- The inverse assembles any family of representatives into one representative. -/
@[simp]
theorem piFactorEquiv_symm_apply_mk (x : ∀ i, (B i).snd) :
    (piFactorEquiv B).symm (fun i ↦ Quotient.mk (x i)) =
      Quotient.mk (⟨fun i ↦ (x i).val,
        (mem_pi_snd B).mpr fun i ↦ (x i).property⟩ : (pi B).snd) := by
  apply (piFactorEquiv B).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [piFactorEquiv_apply_mk]

/-- The product comparison is natural in families of section maps. -/
theorem piFactorEquiv_factorMap {B : ∀ i, Section R (M i)} {C : ∀ i, Section R (N i)}
    {f : ∀ i, M i →ₗ[R] N i} (h : ∀ i, (B i).MapsTo (C i) (f i)) (x : (pi B).Factor) :
    piFactorEquiv C ((MapsTo.piMap h).factorMap x) =
      LinearMap.piMap (fun i ↦ (h i).factorMap) (piFactorEquiv B x) := by
  obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
  funext i
  simp [piFactorEquiv_apply_mk, MapsTo.factorMap_mk]

/-- The coordinate projections on the paired section give the product of paired factors. -/
noncomputable def pairPiFactorEquiv :
    ((pi B).pair (pi D)).Factor ≃ₗ[R] ∀ i, ((B i).pair (D i)).Factor :=
  LinearEquiv.ofBijective _ (factorMap_proj_bijective _ (pair_pi B D)
    fun i ↦ (mapsTo_proj B i).pair (mapsTo_proj D i))

/-- Each component is induced by the projection preserving both sections. -/
theorem pairPiFactorEquiv_apply (x : ((pi B).pair (pi D)).Factor) (i : ι) :
    pairPiFactorEquiv B D x i = ((mapsTo_proj B i).pair (mapsTo_proj D i)).factorMap x := by
  simp only [pairPiFactorEquiv, LinearEquiv.ofBijective_apply, LinearMap.pi_apply]

/-- The paired comparison takes classes coordinatewise without transporting representatives. -/
@[simp]
theorem pairPiFactorEquiv_apply_mk (x : ((pi B).pair (pi D)).snd) (i : ι) :
    pairPiFactorEquiv B D (Quotient.mk x) i = Quotient.mk
      (⟨x.val i, ((mapsTo_proj B i).pair (mapsTo_proj D i)).snd_le x.property⟩ :
        ((B i).pair (D i)).snd) := by
  simp only [pairPiFactorEquiv_apply, MapsTo.factorMap_mk, LinearMap.proj_apply]

/-- A tuple of paired classes lifts to the class of any tuple of representatives. -/
@[simp]
theorem pairPiFactorEquiv_symm_apply_mk (x : ∀ i, ((B i).pair (D i)).snd) :
    (pairPiFactorEquiv B D).symm (fun i ↦ Quotient.mk (x i)) =
      Quotient.mk (⟨fun i ↦ (x i).val, by
        rw [pair_pi]
        exact (mem_pi_snd _).mpr fun i ↦ (x i).property⟩ : ((pi B).pair (pi D)).snd) := by
  apply (pairPiFactorEquiv B D).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [pairPiFactorEquiv_apply_mk]

/-- Under the paired comparison the induced map acts on each coordinate separately. -/
theorem pairPiFactorEquiv_factorMap {B D : ∀ i, Section R (M i)} {C E : ∀ i, Section R (N i)}
    {f : ∀ i, M i →ₗ[R] N i} (h : ∀ i, (B i).MapsTo (C i) (f i))
    (k : ∀ i, (D i).MapsTo (E i) (f i)) (x : ((pi B).pair (pi D)).Factor) :
    pairPiFactorEquiv C E (((MapsTo.piMap h).pair (MapsTo.piMap k)).factorMap x) =
      LinearMap.piMap (fun i ↦ ((h i).pair (k i)).factorMap) (pairPiFactorEquiv B D x) := by
  obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
  funext i
  simp [pairPiFactorEquiv_apply_mk, MapsTo.factorMap_mk]

end Submodule.Section
