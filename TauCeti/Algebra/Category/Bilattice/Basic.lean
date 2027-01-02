/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.ValuationRing
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Exact.Basic

/-!
# Bilattices and their short exact sequences

Let `R` be a ring with an algebra map to a field `K`; the case of interest is a discrete valuation
ring with fraction field `K`, such as `B_dR⁺` inside `B_dR`. A *bilattice* `(V, L₁, L₂)` is a
`K`-vector space `V` with two full `R`-lattices `L₁` and `L₂`. A morphism of bilattices is a
`K`-linear map carrying each lattice of the source into the corresponding lattice of the target.

A morphism `f : V → V'` is *strict* when `f (Lᵢ) = f (V) ∩ Lᵢ'` for `i = 1, 2`. A pair of
morphisms `V' → V → V''` is a *short exact sequence* when the underlying sequence of `K`-spaces
and both sequences of lattices `0 → Lᵢ' → Lᵢ → Lᵢ'' → 0` are short exact. This is the exact
structure on bilattices: a sequence is short exact exactly when it is short exact on `K`-spaces
and both arrows are strict (`TauCeti.Bilattice.shortExact_iff`). Short exactness of the
`K`-spaces alone is not enough: for an element `r` of the Jacobson radical of `R` whose image in
`K` is nonzero, such as a uniformizer of a discrete valuation ring, multiplication by `r` on a
nonzero bilattice is a bijection that is not strict (`TauCeti.Bilattice.not_isStrict_smulHom`),
hence not an isomorphism.
A morphism is an isomorphism exactly when it is bijective and strict
(`TauCeti.Bilattice.isIso_iff_bijective_isStrict`).

Over a valuation ring with fraction field `K`, every `K`-subspace `W` of a bilattice carries the
induced bilattice `(W, L₁ ∩ W, L₂ ∩ W)`, the quotient `V / W` carries the image bilattice, and
`W → V → V / W` is a short exact sequence of bilattices
(`TauCeti.Bilattice.shortExact_subtype_mkQ`). Morphisms killing `W` descend to the quotient
(`TauCeti.Bilattice.liftQ`) and morphisms landing in `W` factor through the subspace
(`TauCeti.Bilattice.codRestrict`).

Over a discrete valuation ring the *type* of a bilattice is the multiset of elementary divisors of
`L₂` relative to `L₁` (`Submodule.latticeElementaryDivisors`); isomorphic bilattices have the same
type (`TauCeti.Bilattice.type_eq_of_iso`), and exchanging the two lattices negates it
(`TauCeti.Bilattice.type_swap`).

## Main definitions

* `TauCeti.Bilattice R K`: the category of bilattices.
* `TauCeti.Bilattice.Hom.IsStrict`: strict morphisms.
* `TauCeti.Bilattice.ShortExact`: short exact sequences of bilattices.
* `TauCeti.Bilattice.subspace`, `TauCeti.Bilattice.quotient`: the bilattices induced on a subspace
  and on the quotient by it.
* `TauCeti.Bilattice.type`: the elementary-divisor type.
* `TauCeti.Bilattice.swap`: the bilattice with the two lattices exchanged.

## References

* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures I*, §3.1 and
  Definition 3.2.1, <https://arxiv.org/abs/2308.11065>.
-/

public section

open CategoryTheory Module Submodule

universe w u v

namespace TauCeti

/-- A **bilattice** over `R ⊆ K`: a `K`-vector space `V` with two full `R`-lattices `L₁` and `L₂`,
finitely generated `R`-submodules spanning `V` over `K` in which `R`-linearly independent families
are `K`-linearly independent. -/
structure Bilattice (R : Type u) (K : Type v) [CommRing R] [Field K] [Algebra R K] where
  /-- The underlying vector space. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isVectorSpace : Module K carrier]
  [isModule : Module R carrier]
  [isScalarTower : IsScalarTower R K carrier]
  /-- The first lattice `L₁`. -/
  lattice₁ : Submodule R carrier
  /-- The second lattice `L₂`. -/
  lattice₂ : Submodule R carrier
  [isFullLattice₁ : lattice₁.IsFullLattice K]
  [isFullLattice₂ : lattice₂.IsFullLattice K]

namespace Bilattice

attribute [instance] isAddCommGroup isVectorSpace isModule isScalarTower isFullLattice₁
  isFullLattice₂

section Category

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]

instance : CoeSort (Bilattice.{w} R K) (Type w) := ⟨carrier⟩

/-- The underlying space of a bilattice is finite-dimensional. -/
instance (X : Bilattice.{w} R K) : FiniteDimensional K X :=
  Module.Finite.of_isFullLattice X.lattice₁

instance (X : Bilattice.{w} R K) : Module.Finite R X.lattice₁ :=
  IsLattice.finite K X.lattice₁

instance [IsDomain R] [ValuationRing R] [FaithfulSMul R K] (X : Bilattice.{w} R K) :
    Module.Free R X.lattice₁ :=
  IsLattice.free_of_valuationRing K X.lattice₁

instance (X : Bilattice.{w} R K) : Module.Finite R X.lattice₂ :=
  IsLattice.finite K X.lattice₂

instance [IsDomain R] [ValuationRing R] [FaithfulSMul R K] (X : Bilattice.{w} R K) :
    Module.Free R X.lattice₂ :=
  IsLattice.free_of_valuationRing K X.lattice₂

/-- Bundle two full lattices `L₁`, `L₂` of a `K`-vector space as a bilattice. -/
abbrev of (K : Type v) [Field K] [Algebra R K] {V : Type w} [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V] (L₁ L₂ : Submodule R V) [L₁.IsFullLattice K]
    [L₂.IsFullLattice K] : Bilattice.{w} R K :=
  ⟨V, L₁, L₂⟩

/-- A morphism of bilattices: a `K`-linear map carrying each lattice of the source into the
corresponding lattice of the target. -/
@[ext]
structure Hom (X Y : Bilattice.{w} R K) where
  /-- The underlying `K`-linear map. -/
  hom : X →ₗ[K] Y
  /-- The map carries the first lattice into the first lattice. -/
  apply_mem_lattice₁ : ∀ x ∈ X.lattice₁, hom x ∈ Y.lattice₁
  /-- The map carries the second lattice into the second lattice. -/
  apply_mem_lattice₂ : ∀ x ∈ X.lattice₂, hom x ∈ Y.lattice₂

instance : Category (Bilattice.{w} R K) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x hx ↦ g.apply_mem_lattice₁ _ (f.apply_mem_lattice₁ x hx),
    fun x hx ↦ g.apply_mem_lattice₂ _ (f.apply_mem_lattice₂ x hx)⟩

variable {X Y Z : Bilattice.{w} R K}

/-- Morphisms of bilattices are determined by their underlying linear maps. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp]
theorem hom_id (X : Bilattice.{w} R K) : (𝟙 X : X ⟶ X).hom = LinearMap.id := (rfl)

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom ∘ₗ f.hom := (rfl)

/-- Forget both lattices, retaining the underlying vector space. -/
@[expose, simps]
def forgetToModuleCat : Bilattice.{w} R K ⥤ ModuleCat.{w} K where
  obj X := ModuleCat.of K X
  map f := ModuleCat.ofHom f.hom

instance : (forgetToModuleCat.{w,u,v} (R := R) (K := K)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- Bundle a linear map carrying each lattice into the corresponding lattice as a morphism. -/
abbrev ofHom (f : X →ₗ[K] Y) (h₁ : ∀ x ∈ X.lattice₁, f x ∈ Y.lattice₁)
    (h₂ : ∀ x ∈ X.lattice₂, f x ∈ Y.lattice₂) : X ⟶ Y :=
  ⟨f, h₁, h₂⟩

@[simp]
theorem hom_ofHom (f : X →ₗ[K] Y) (h₁ : ∀ x ∈ X.lattice₁, f x ∈ Y.lattice₁)
    (h₂ : ∀ x ∈ X.lattice₂, f x ∈ Y.lattice₂) : (ofHom f h₁ h₂).hom = f := (rfl)

/-- A morphism carries the first lattice into the first lattice. -/
theorem map_lattice₁_le (f : X ⟶ Y) : X.lattice₁.map (f.hom.restrictScalars R) ≤ Y.lattice₁ :=
  map_le_iff_le_comap.2 f.apply_mem_lattice₁

/-- A morphism carries the second lattice into the second lattice. -/
theorem map_lattice₂_le (f : X ⟶ Y) : X.lattice₂.map (f.hom.restrictScalars R) ≤ Y.lattice₂ :=
  map_le_iff_le_comap.2 f.apply_mem_lattice₂

/-- The `R`-linear map `L₁ → L₁'` induced by a morphism of bilattices. -/
def Hom.lattice₁Map (f : X ⟶ Y) : X.lattice₁ →ₗ[R] Y.lattice₁ :=
  (f.hom.restrictScalars R).restrict f.apply_mem_lattice₁

/-- The `R`-linear map `L₂ → L₂'` induced by a morphism of bilattices. -/
def Hom.lattice₂Map (f : X ⟶ Y) : X.lattice₂ →ₗ[R] Y.lattice₂ :=
  (f.hom.restrictScalars R).restrict f.apply_mem_lattice₂

theorem Hom.lattice₁Map_def (f : X ⟶ Y) :
    f.lattice₁Map = (f.hom.restrictScalars R).restrict f.apply_mem_lattice₁ := (rfl)

theorem Hom.lattice₂Map_def (f : X ⟶ Y) :
    f.lattice₂Map = (f.hom.restrictScalars R).restrict f.apply_mem_lattice₂ := (rfl)

@[simp]
theorem Hom.coe_lattice₁Map_apply (f : X ⟶ Y) (x : X.lattice₁) :
    (f.lattice₁Map x : Y) = f.hom x := (rfl)

@[simp]
theorem Hom.coe_lattice₂Map_apply (f : X ⟶ Y) (x : X.lattice₂) :
    (f.lattice₂Map x : Y) = f.hom x := (rfl)

@[simp]
theorem lattice₁Map_id (X : Bilattice.{w} R K) :
    (𝟙 X : X ⟶ X).lattice₁Map = LinearMap.id := (rfl)

@[simp]
theorem lattice₂Map_id (X : Bilattice.{w} R K) :
    (𝟙 X : X ⟶ X).lattice₂Map = LinearMap.id := (rfl)

@[simp]
theorem lattice₁Map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).lattice₁Map = g.lattice₁Map ∘ₗ f.lattice₁Map := (rfl)

@[simp]
theorem lattice₂Map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).lattice₂Map = g.lattice₂Map ∘ₗ f.lattice₂Map := (rfl)

/-- Surjectivity on the first lattice means its image is the entire target lattice. -/
theorem surjective_lattice₁Map_iff {f : X ⟶ Y} :
    Function.Surjective f.lattice₁Map ↔ X.lattice₁.map (f.hom.restrictScalars R) = Y.lattice₁ :=
  LinearMap.surjective_restrict_iff _

/-- Surjectivity on the second lattice means its image is the entire target lattice. -/
theorem surjective_lattice₂Map_iff {f : X ⟶ Y} :
    Function.Surjective f.lattice₂Map ↔ X.lattice₂.map (f.hom.restrictScalars R) = Y.lattice₂ :=
  LinearMap.surjective_restrict_iff _

/-- Bundle a linear equivalence carrying each lattice onto the corresponding lattice as an
isomorphism of bilattices. -/
def isoMk (e : X ≃ₗ[K] Y) (h₁ : X.lattice₁.map (e.toLinearMap.restrictScalars R) = Y.lattice₁)
    (h₂ : X.lattice₂.map (e.toLinearMap.restrictScalars R) = Y.lattice₂) : X ≅ Y where
  hom := ofHom e.toLinearMap (fun x hx ↦ h₁ ▸ mem_map_of_mem hx)
    (fun x hx ↦ h₂ ▸ mem_map_of_mem hx)
  inv := ofHom e.symm.toLinearMap
    (fun y hy ↦ by
      rw [← h₁] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using hx)
    (fun y hy ↦ by
      rw [← h₂] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using hx)
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

@[simp]
theorem isoMk_hom_hom (e : X ≃ₗ[K] Y)
    (h₁ : X.lattice₁.map (e.toLinearMap.restrictScalars R) = Y.lattice₁)
    (h₂ : X.lattice₂.map (e.toLinearMap.restrictScalars R) = Y.lattice₂) :
    (isoMk e h₁ h₂).hom.hom = e.toLinearMap := (rfl)

@[simp]
theorem isoMk_inv_hom (e : X ≃ₗ[K] Y)
    (h₁ : X.lattice₁.map (e.toLinearMap.restrictScalars R) = Y.lattice₁)
    (h₂ : X.lattice₂.map (e.toLinearMap.restrictScalars R) = Y.lattice₂) :
    (isoMk e h₁ h₂).inv.hom = e.symm.toLinearMap := (rfl)

/-! ### Strict morphisms -/

/-- A morphism `f : V → V'` of bilattices is **strict** when it maps each lattice `Lᵢ` onto the
part `f (V) ∩ Lᵢ'` of the corresponding target lattice lying in its image. -/
structure Hom.IsStrict (f : X ⟶ Y) : Prop where
  /-- The image of `L₁` is `f (V) ∩ L₁'`. -/
  map_lattice₁ : X.lattice₁.map (f.hom.restrictScalars R) =
    Y.lattice₁ ⊓ LinearMap.range (f.hom.restrictScalars R)
  /-- The image of `L₂` is `f (V) ∩ L₂'`. -/
  map_lattice₂ : X.lattice₂.map (f.hom.restrictScalars R) =
    Y.lattice₂ ⊓ LinearMap.range (f.hom.restrictScalars R)

/-- A surjective morphism is strict exactly when it maps each lattice onto the corresponding
target lattice. -/
theorem isStrict_iff_of_surjective {f : X ⟶ Y} (hf : Function.Surjective f.hom) :
    f.IsStrict ↔ X.lattice₁.map (f.hom.restrictScalars R) = Y.lattice₁ ∧
      X.lattice₂.map (f.hom.restrictScalars R) = Y.lattice₂ := by
  have : LinearMap.range (f.hom.restrictScalars R) = ⊤ := LinearMap.range_eq_top.2 hf
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by simpa [this] using h₁, by simpa [this] using h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by simpa [this] using h₁, by simpa [this] using h₂⟩⟩

/-- An injective morphism is strict exactly when each lattice of the source is the preimage of the
corresponding target lattice. -/
theorem isStrict_iff_of_injective {f : X ⟶ Y} (hf : Function.Injective f.hom) :
    f.IsStrict ↔ Y.lattice₁.comap (f.hom.restrictScalars R) = X.lattice₁ ∧
      Y.lattice₂.comap (f.hom.restrictScalars R) = X.lattice₂ := by
  have hf' : Function.Injective (f.hom.restrictScalars R) := hf
  have key (A : Submodule R X) (B : Submodule R Y) :
      A.map (f.hom.restrictScalars R) = B ⊓ LinearMap.range (f.hom.restrictScalars R) ↔
        B.comap (f.hom.restrictScalars R) = A := by
    rw [inf_comm, ← map_comap_eq, (map_injective_of_injective hf').eq_iff, eq_comm]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(key _ _).1 h₁, (key _ _).1 h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨(key _ _).2 h₁, (key _ _).2 h₂⟩⟩

/-- A morphism is an isomorphism exactly when it is bijective and strict. -/
theorem isIso_iff_bijective_isStrict {f : X ⟶ Y} :
    IsIso f ↔ Function.Bijective f.hom ∧ f.IsStrict := by
  constructor
  · intro
    have hl : (inv f).hom ∘ₗ f.hom = LinearMap.id := by rw [← hom_comp, IsIso.hom_inv_id, hom_id]
    have hr : f.hom ∘ₗ (inv f).hom = LinearMap.id := by rw [← hom_comp, IsIso.inv_hom_id, hom_id]
    have hb : Function.Bijective f.hom :=
      ⟨Function.LeftInverse.injective (g := (inv f).hom) (LinearMap.congr_fun hl),
        Function.RightInverse.surjective (g := (inv f).hom) (LinearMap.congr_fun hr)⟩
    -- Every vector of a target lattice is the image of its preimage, which lies in the source
    -- lattice because the inverse is a morphism.
    exact ⟨hb, (isStrict_iff_of_surjective hb.2).2
      ⟨le_antisymm (map_lattice₁_le f) fun y hy ↦
          ⟨(inv f).hom y, (inv f).apply_mem_lattice₁ y hy, LinearMap.congr_fun hr y⟩,
        le_antisymm (map_lattice₂_le f) fun y hy ↦
          ⟨(inv f).hom y, (inv f).apply_mem_lattice₂ y hy, LinearMap.congr_fun hr y⟩⟩⟩
  · rintro ⟨hb, hs⟩
    obtain ⟨h₁, h₂⟩ := (isStrict_iff_of_surjective hb.2).1 hs
    exact (isoMk (LinearEquiv.ofBijective f.hom hb) h₁ h₂).isIso_hom

/-- An isomorphism of bilattices is strict. -/
theorem isStrict_of_isIso (f : X ⟶ Y) [IsIso f] : f.IsStrict :=
  (isIso_iff_bijective_isStrict.1 inferInstance).2

/-! ### Short exact sequences -/

/-- A pair of morphisms `V' → V → V''` of bilattices is a **short exact sequence** when the
underlying sequence `0 → V' → V → V'' → 0` of `K`-spaces and both sequences of lattices
`0 → Lᵢ' → Lᵢ → Lᵢ'' → 0` are short exact. On the lattices, injectivity of `Lᵢ' → Lᵢ` follows
from that of `V' → V` (`TauCeti.Bilattice.ShortExact.injective_lattice₁Map`). -/
structure ShortExact (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  /-- The map `V' → V` is injective. -/
  injective : Function.Injective f.hom
  /-- The sequence `V' → V → V''` is exact. -/
  exact : Function.Exact f.hom g.hom
  /-- The map `V → V''` is surjective. -/
  surjective : Function.Surjective g.hom
  /-- The sequence `L₁' → L₁ → L₁''` is exact. -/
  exact_lattice₁Map : Function.Exact f.lattice₁Map g.lattice₁Map
  /-- The map `L₁ → L₁''` is surjective. -/
  surjective_lattice₁Map : Function.Surjective g.lattice₁Map
  /-- The sequence `L₂' → L₂ → L₂''` is exact. -/
  exact_lattice₂Map : Function.Exact f.lattice₂Map g.lattice₂Map
  /-- The map `L₂ → L₂''` is surjective. -/
  surjective_lattice₂Map : Function.Surjective g.lattice₂Map

/-- The map `L₁' → L₁` in a short exact sequence of bilattices is injective. -/
theorem ShortExact.injective_lattice₁Map {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExact f g) :
    Function.Injective f.lattice₁Map :=
  fun _ _ hxy ↦ Subtype.ext (h.injective (congrArg Subtype.val hxy))

/-- The map `L₂' → L₂` in a short exact sequence of bilattices is injective. -/
theorem ShortExact.injective_lattice₂Map {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExact f g) :
    Function.Injective f.lattice₂Map :=
  fun _ _ hxy ↦ Subtype.ext (h.injective (congrArg Subtype.val hxy))

/-- **The exact structure on bilattices.** A pair of morphisms of bilattices is a short exact
sequence exactly when it is short exact on the underlying `K`-spaces and both morphisms are
strict. -/
theorem shortExact_iff {f : X ⟶ Y} {g : Y ⟶ Z} :
    ShortExact f g ↔ Function.Injective f.hom ∧ Function.Exact f.hom g.hom ∧
      Function.Surjective g.hom ∧ f.IsStrict ∧ g.IsStrict := by
  have hker (hfg : Function.Exact f.hom g.hom) : LinearMap.ker (g.hom.restrictScalars R) =
      LinearMap.range (f.hom.restrictScalars R) := SetLike.ext fun y ↦ hfg y
  constructor
  · rintro ⟨hf, hfg, hg, h₁, s₁, h₂, s₂⟩
    rw [isStrict_iff_of_surjective hg]
    exact ⟨hf, hfg, hg, ⟨by rw [← hker hfg]; exact (LinearMap.exact_restrict_iff _ _).1 h₁,
      by rw [← hker hfg]; exact (LinearMap.exact_restrict_iff _ _).1 h₂⟩,
      (LinearMap.surjective_restrict_iff _).1 s₁, (LinearMap.surjective_restrict_iff _).1 s₂⟩
  · rintro ⟨hf, hfg, hg, ⟨hf₁, hf₂⟩, hgs⟩
    obtain ⟨hg₁, hg₂⟩ := (isStrict_iff_of_surjective hg).1 hgs
    exact ⟨hf, hfg, hg, (LinearMap.exact_restrict_iff _ _).2 (by rw [hker hfg]; exact hf₁),
      (LinearMap.surjective_restrict_iff _).2 hg₁,
      (LinearMap.exact_restrict_iff _ _).2 (by rw [hker hfg]; exact hf₂),
      (LinearMap.surjective_restrict_iff _).2 hg₂⟩

/-- The first morphism of a short exact sequence of bilattices is strict. -/
theorem ShortExact.isStrict_left {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExact f g) : f.IsStrict :=
  (shortExact_iff.1 h).2.2.2.1

/-- The second morphism of a short exact sequence of bilattices is strict. -/
theorem ShortExact.isStrict_right {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExact f g) : g.IsStrict :=
  (shortExact_iff.1 h).2.2.2.2

/-! ### Multiplication by a scalar -/

/-- Multiplication by a scalar `r ∈ R` as an endomorphism of a bilattice. -/
def smulHom (X : Bilattice.{w} R K) (r : R) : X ⟶ X :=
  ofHom (algebraMap R K r • LinearMap.id)
    (fun x hx ↦ by simpa [algebraMap_smul] using X.lattice₁.smul_mem r hx)
    (fun x hx ↦ by simpa [algebraMap_smul] using X.lattice₂.smul_mem r hx)

@[simp]
theorem smulHom_hom_apply (X : Bilattice.{w} R K) (r : R) (x : X) :
    (X.smulHom r).hom x = r • x := by
  simp [smulHom, algebraMap_smul]

/-- Multiplication by a scalar whose image in `K` is nonzero is bijective. -/
theorem bijective_smulHom (X : Bilattice.{w} R K) {r : R} (hr : algebraMap R K r ≠ 0) :
    Function.Bijective (X.smulHom r).hom := by
  have : (X.smulHom r).hom = (LinearEquiv.smulOfNeZero K X _ hr).toLinearMap := by
    ext x
    simp [algebraMap_smul]
  rw [this]
  exact LinearEquiv.bijective _

/-- **Multiplication by an element of the Jacobson radical is not strict.** Multiplication by an
element `r` of the Jacobson radical of `R` (for a local ring, of its maximal ideal) whose image in
`K` is nonzero, on a nonzero bilattice, is a bijection, but it is not strict: strictness would
give `r L₁ = L₁`, which Nakayama's lemma rules out. The hypothesis on the image of `r` is needed:
for `algebraMap R K r = 0` the map is zero, and the zero map is strict. -/
theorem not_isStrict_smulHom (X : Bilattice.{w} R K) [Nontrivial X] {r : R}
    (hr : r ∈ Ring.jacobson R) (hr₀ : algebraMap R K r ≠ 0) : ¬ (X.smulHom r).IsStrict := by
  intro h
  have hmap := ((isStrict_iff_of_surjective (X.bijective_smulHom hr₀).2).1 h).1
  have hle : X.lattice₁ ≤ Ideal.span {r} • X.lattice₁ := by
    intro x hx
    rw [← hmap] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using smul_mem_smul (Ideal.mem_span_singleton_self r) hy
  have hbot := eq_bot_of_le_smul_of_le_jacobson (Ideal.span {r}) X.lattice₁ (IsLattice.fg K _) hle
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 hr))
  have := IsFullLattice.span_eq_top (R := R) (A := K) (M := X.lattice₁)
  rw [hbot, bot_coe, span_zero_singleton] at this
  exact bot_ne_top this

/-- Multiplication by an element of the Jacobson radical of `R` on a nonzero bilattice is not an
isomorphism. When its image in `K` is nonzero it is bijective but not strict
(`TauCeti.Bilattice.not_isStrict_smulHom`); otherwise it is the zero map. -/
theorem not_isIso_smulHom (X : Bilattice.{w} R K) [Nontrivial X] {r : R}
    (hr : r ∈ Ring.jacobson R) : ¬ IsIso (X.smulHom r) := by
  intro h
  obtain ⟨hb, hs⟩ := isIso_iff_bijective_isStrict.1 h
  by_cases hr₀ : algebraMap R K r = 0
  · obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact hx (hb.1 (by simp [← algebraMap_smul K r, hr₀]))
  · exact X.not_isStrict_smulHom hr hr₀ hs

/-- The bilattice `(V, L₂, L₁)` obtained by exchanging the two lattices. -/
abbrev swap (X : Bilattice.{w} R K) : Bilattice.{w} R K :=
  of K X.lattice₂ X.lattice₁

@[simp]
theorem swap_lattice₁ (X : Bilattice.{w} R K) : X.swap.lattice₁ = X.lattice₂ := (rfl)

@[simp]
theorem swap_lattice₂ (X : Bilattice.{w} R K) : X.swap.lattice₂ = X.lattice₁ := (rfl)

@[simp]
theorem swap_swap (X : Bilattice.{w} R K) : X.swap.swap = X := (rfl)

/-- The rank-one bilattice `(K, R, R)`, both lattices being the `R`-span of `1`. -/
abbrev unit (R : Type u) (K : Type v) [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] :
    Bilattice.{v} R K :=
  have := isFullLattice_span_singleton R (K := K) (v := (1 : K)) (by simp)
  of K (span R {(1 : K)}) (span R {1})

@[simp]
theorem unit_lattice₁ [FaithfulSMul R K] : (unit R K).lattice₁ = span R {1} := (rfl)

@[simp]
theorem unit_lattice₂ [FaithfulSMul R K] : (unit R K).lattice₂ = span R {1} := (rfl)

end Category

/-! ### Subspaces and quotients -/

section Quotient

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The bilattice `(V / W, L₁ / (L₁ ∩ W), L₂ / (L₂ ∩ W))` induced on the quotient by a subspace
`W`: its lattices are the images of `L₁` and `L₂`. -/
abbrev quotient (X : Bilattice.{w} R K) (W : Submodule K X) : Bilattice.{w} R K :=
  of K (X.lattice₁.map (W.mkQ.restrictScalars R)) (X.lattice₂.map (W.mkQ.restrictScalars R))

@[simp]
theorem quotient_lattice₁ (X : Bilattice.{w} R K) (W : Submodule K X) :
    (X.quotient W).lattice₁ = X.lattice₁.map (W.mkQ.restrictScalars R) := (rfl)

@[simp]
theorem quotient_lattice₂ (X : Bilattice.{w} R K) (W : Submodule K X) :
    (X.quotient W).lattice₂ = X.lattice₂.map (W.mkQ.restrictScalars R) := (rfl)

/-- The projection onto the bilattice induced on a quotient. -/
def mkQ (X : Bilattice.{w} R K) (W : Submodule K X) : X ⟶ X.quotient W :=
  ofHom W.mkQ (fun _ hx ↦ mem_map_of_mem hx) (fun _ hx ↦ mem_map_of_mem hx)

@[simp]
theorem mkQ_hom (X : Bilattice.{w} R K) (W : Submodule K X) : (X.mkQ W).hom = W.mkQ := (rfl)

/-- The projection onto the bilattice induced on a quotient is strict. -/
theorem isStrict_mkQ (X : Bilattice.{w} R K) (W : Submodule K X) : (X.mkQ W).IsStrict :=
  (isStrict_iff_of_surjective W.mkQ_surjective).2 ⟨rfl, rfl⟩

/-- A morphism of bilattices killing `W` descends to the bilattice induced on the quotient by `W`.
-/
def liftQ (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K} (f : X ⟶ Y)
    (h : W ≤ LinearMap.ker f.hom) : X.quotient W ⟶ Y :=
  ofHom (W.liftQ f.hom h)
    (fun _ ⟨x, hx, hy⟩ ↦ hy ▸ f.apply_mem_lattice₁ x hx)
    (fun _ ⟨x, hx, hy⟩ ↦ hy ▸ f.apply_mem_lattice₂ x hx)

@[simp]
theorem liftQ_hom (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K} (f : X ⟶ Y)
    (h : W ≤ LinearMap.ker f.hom) : (X.liftQ W f h).hom = W.liftQ f.hom h := (rfl)

@[simp, reassoc]
theorem mkQ_liftQ (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K} (f : X ⟶ Y)
    (h : W ≤ LinearMap.ker f.hom) : X.mkQ W ≫ X.liftQ W f h = f :=
  hom_ext (W.liftQ_mkQ f.hom h)

/-- Morphisms out of the bilattice induced on a quotient agree once they agree after the
projection. -/
theorem quotient_hom_ext (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K}
    {g₁ g₂ : X.quotient W ⟶ Y} (h : X.mkQ W ≫ g₁ = X.mkQ W ≫ g₂) : g₁ = g₂ :=
  hom_ext (W.linearMap_qext (congrArg Hom.hom h))

/-- The descent of a morphism to the quotient is the unique morphism factoring it. -/
theorem liftQ_unique (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K}
    (f : X ⟶ Y) (h : W ≤ LinearMap.ker f.hom) (g : X.quotient W ⟶ Y) (hg : X.mkQ W ≫ g = f) :
    g = X.liftQ W f h :=
  X.quotient_hom_ext W (by rw [hg, mkQ_liftQ])

end Quotient

section Subspace

variable {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The bilattice `(W, L₁ ∩ W, L₂ ∩ W)` induced on a subspace `W`. -/
abbrev subspace (X : Bilattice.{w} R K) (W : Submodule K X) : Bilattice.{w} R K :=
  of K (X.lattice₁.comap (W.subtype.restrictScalars R))
    (X.lattice₂.comap (W.subtype.restrictScalars R))

@[simp]
theorem subspace_lattice₁ (X : Bilattice.{w} R K) (W : Submodule K X) :
    (X.subspace W).lattice₁ = X.lattice₁.comap (W.subtype.restrictScalars R) := (rfl)

@[simp]
theorem subspace_lattice₂ (X : Bilattice.{w} R K) (W : Submodule K X) :
    (X.subspace W).lattice₂ = X.lattice₂.comap (W.subtype.restrictScalars R) := (rfl)

/-- The inclusion of the bilattice induced on a subspace. -/
def subtype (X : Bilattice.{w} R K) (W : Submodule K X) : X.subspace W ⟶ X :=
  ofHom W.subtype (fun _ hx ↦ hx) (fun _ hx ↦ hx)

@[simp]
theorem subtype_hom (X : Bilattice.{w} R K) (W : Submodule K X) :
    (X.subtype W).hom = W.subtype := (rfl)

/-- The inclusion of the bilattice induced on a subspace is strict. -/
theorem isStrict_subtype (X : Bilattice.{w} R K) (W : Submodule K X) : (X.subtype W).IsStrict :=
  (isStrict_iff_of_injective W.injective_subtype).2 ⟨rfl, rfl⟩

/-- A morphism of bilattices landing in `W` factors through the bilattice induced on `W`. -/
def codRestrict (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K} (f : Y ⟶ X)
    (h : ∀ y, f.hom y ∈ W) : Y ⟶ X.subspace W :=
  ofHom (f.hom.codRestrict W h) (fun y hy ↦ f.apply_mem_lattice₁ y hy)
    (fun y hy ↦ f.apply_mem_lattice₂ y hy)

@[simp]
theorem codRestrict_hom (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K}
    (f : Y ⟶ X) (h : ∀ y, f.hom y ∈ W) : (X.codRestrict W f h).hom = f.hom.codRestrict W h :=
  (rfl)

@[simp, reassoc]
theorem codRestrict_subtype (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K}
    (f : Y ⟶ X) (h : ∀ y, f.hom y ∈ W) : X.codRestrict W f h ≫ X.subtype W = f :=
  hom_ext (LinearMap.subtype_comp_codRestrict f.hom W h)

/-- Morphisms into the bilattice induced on a subspace agree once they agree after the inclusion.
-/
theorem subspace_hom_ext (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K}
    {g₁ g₂ : Y ⟶ X.subspace W} (h : g₁ ≫ X.subtype W = g₂ ≫ X.subtype W) : g₁ = g₂ :=
  hom_ext (LinearMap.ext fun y ↦ Subtype.ext (LinearMap.congr_fun (congrArg Hom.hom h) y))

/-- The factorisation of a morphism through a subspace is the unique morphism factoring it. -/
theorem codRestrict_unique (X : Bilattice.{w} R K) (W : Submodule K X) {Y : Bilattice.{w} R K}
    (f : Y ⟶ X) (h : ∀ y, f.hom y ∈ W) (g : Y ⟶ X.subspace W) (hg : g ≫ X.subtype W = f) :
    g = X.codRestrict W f h :=
  X.subspace_hom_ext W (by rw [hg, codRestrict_subtype])

/-- **Subspaces give short exact sequences.** For a subspace `W` of a bilattice `V`, the
sequence `W → V → V / W` of induced bilattices is short exact. -/
theorem shortExact_subtype_mkQ (X : Bilattice.{w} R K) (W : Submodule K X) :
    ShortExact (X.subtype W) (X.mkQ W) :=
  shortExact_iff.2 ⟨W.injective_subtype, LinearMap.exact_subtype_mkQ W, W.mkQ_surjective,
    X.isStrict_subtype W, X.isStrict_mkQ W⟩

end Subspace

/-! ### The elementary-divisor type -/

section ElementaryDivisors

variable {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {X Y : Bilattice.{w} R K}

/-- The **type** of a bilattice `(V, L₁, L₂)`: the multiset of elementary divisors `aⱼ` for which
`L₂` has a basis `t ^ aⱼ bⱼ` with `b` a basis of `L₁` and `t` a uniformizer. -/
noncomputable def type (X : Bilattice.{w} R K) : Multiset ℤ :=
  X.lattice₁.latticeElementaryDivisors K X.lattice₂

theorem type_def (X : Bilattice.{w} R K) :
    X.type = X.lattice₁.latticeElementaryDivisors K X.lattice₂ := (rfl)

/-- Isomorphic bilattices have the same type. -/
theorem type_eq_of_iso (e : X ≅ Y) : X.type = Y.type := by
  obtain ⟨hb, hs⟩ := isIso_iff_bijective_isStrict.1 (inferInstance : IsIso e.hom)
  obtain ⟨h₁, h₂⟩ := (isStrict_iff_of_surjective hb.2).1 hs
  set f := LinearEquiv.ofBijective e.hom.hom hb
  have hf : f.toLinearMap = e.hom.hom := LinearMap.ext (LinearEquiv.ofBijective_apply _)
  rw [← hf] at h₁ h₂
  rw [type_def, type_def, ← Submodule.latticeElementaryDivisors_map X.lattice₁ X.lattice₂ f]
  simp only [h₁, h₂]

/-- Exchanging the two lattices negates the type. -/
theorem type_swap (X : Bilattice.{w} R K) : X.swap.type = X.type.map Neg.neg :=
  Submodule.latticeElementaryDivisors_swap X.lattice₁ X.lattice₂

/-- The rank-one bilattice `(K, R, R)` has type `{0}`. -/
@[simp]
theorem type_unit : (unit R K).type = {0} := by
  rw [type_def, Submodule.latticeElementaryDivisors_self]
  simp

end ElementaryDivisors

end Bilattice

end TauCeti
