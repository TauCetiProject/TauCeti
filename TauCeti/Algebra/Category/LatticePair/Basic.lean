/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Lattice pairs

Let `R` and `A` be commutative rings and let `B` be an algebra over both. A *lattice pair*
`(T, Ξ)` consists of a finite free `R`-module `T` and a free full `A`-lattice `Ξ` in the scalar
extension `B ⊗[R] T`. When `B` is the total fraction ring of `A`, the lattices are exactly the
finite free `A`-submodules whose `B`-span is `B ⊗[R] T`
(`TauCeti.LatticePair.isFullLattice_iff`). A morphism `(T, Ξ) → (T', Ξ')` is an `R`-linear map
`T → T'` whose scalar extension `B ⊗[R] T → B ⊗[R] T'` carries `Ξ` into `Ξ'`.

The motivating case is `R = ℤ_p`, `A = B_dR⁺` and `B = B_dR`: then `T` is an étale lattice, `Ξ` a
de Rham lattice, and Fargues' theorem says that these pairs are equivalent to finite free
Breuil–Kisin–Fargues modules over `A_inf`. That case is treated in
`TauCeti.RingTheory.Perfectoid.BDeRham.LatticePair`; here the rings are arbitrary, and no map
`R → A` is needed.

The *standard lattice* of `T` is the `A`-span of the vectors `1 ⊗ t`. If `R → B` factors through
`A`, it is the image of `A ⊗[R] T`, to which it is isomorphic when `A → B` is injective. If `B` is
obtained from `A` by inverting an element `ξ`, every lattice `Ξ` satisfies
`ξⁿ Ξ₀ ⊆ Ξ ⊆ ξ⁻ⁿ Ξ₀` for some `n`, where `Ξ₀` is the standard lattice.

On `T = R` every unit `u` of `B` gives the pair `(R, u A)`. If `ξ ∈ A` is a unit in `B` but not in
`A`, then `(R, ξ⁻¹ A)` is not isomorphic to the standard pair `(R, A)`.

## Main definitions

* `TauCeti.LatticePair R A B`: the category of lattice pairs.
* `TauCeti.LatticePair.of`: bundle a finite free module and a free full lattice.
* `TauCeti.LatticePair.isoMk`: an isomorphism from a linear equivalence matching the lattices.
* `TauCeti.LatticePair.forget`: the forgetful functor `(T, Ξ) ↦ T`.
* `TauCeti.LatticePair.latticeFunctor`: the functor `(T, Ξ) ↦ Ξ`.
* `TauCeti.LatticePair.standardLattice`, `TauCeti.LatticePair.standard`: the standard lattice and
  the standard pair of a finite free `R`-module.
* `TauCeti.LatticePair.standardLatticeEquiv`: the standard lattice is `A ⊗[R] T`.
* `TauCeti.LatticePair.line`: the pair `(R, u A)` for a unit `u` of `B`.

## Main results

* `TauCeti.LatticePair.hom_ext`: morphisms agree when their linear maps agree on `T`.
* `TauCeti.LatticePair.exists_hom_eq_iff`: a linear map underlies a morphism exactly when its
  scalar extension carries `Ξ` into `Ξ'`.
* `TauCeti.LatticePair.isIso_iff`: isomorphisms are the bijections matching the lattices.
* `TauCeti.LatticePair.exists_zpow_smul_standardLattice_le`: every lattice lies between two
  multiples of the standard one.
* `TauCeti.LatticePair.finrank_lattice`, `TauCeti.LatticePair.lattice_eq_bot_iff`: `Ξ` has the
  rank of `T`, and it is zero exactly when `T` is.
* `TauCeti.LatticePair.isEmpty_iso_line_inv`: `(R, ξ⁻¹ A)` is not isomorphic to the standard pair.

## Implementation notes

The lattice condition is Mathlib's `Submodule.IsFullLattice`, as for
`TauCeti.PhiNLatticeModule`, whose isocrystals live over a field and whose API this file follows.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Theorem 4.28, <https://arxiv.org/abs/1602.03148>.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), Proposition 12.4.6 and Theorem 14.1.1.
-/

public section

open CategoryTheory Module TensorProduct
open scoped Pointwise

universe u r v w

namespace TauCeti

/-- A **lattice pair** `(T, Ξ)`: a finite free `R`-module `T` with a free full `A`-lattice `Ξ` in
`B ⊗[R] T`. For `B` the total fraction ring of `A`, the condition on `Ξ` says that it is a finite
free `A`-submodule whose `B`-span is everything (`TauCeti.LatticePair.isFullLattice_iff`). -/
structure LatticePair (R : Type r) (A : Type v) (B : Type w) [CommRing R] [CommRing A]
    [CommRing B] [Algebra A B] [Algebra R B] where
  /-- The underlying `R`-module `T`. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  [free : Module.Free R carrier]
  [finite : Module.Finite R carrier]
  /-- The lattice `Ξ` in `B ⊗[R] T`. -/
  lattice : Submodule A (B ⊗[R] carrier)
  [isFullLattice : lattice.IsFullLattice B]
  [free_lattice : Module.Free A lattice]

namespace LatticePair

attribute [instance] isAddCommGroup isModule free finite isFullLattice free_lattice

section General

variable {R : Type r} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B]

instance : CoeSort (LatticePair.{u} R A B) (Type u) := ⟨carrier⟩

/-- The lattice of a lattice pair is a finite `A`-module. -/
instance (X : LatticePair.{u} R A B) : Module.Finite A X.lattice :=
  Submodule.IsLattice.finite B X.lattice

/-- Bundle a finite free `R`-module `T` and a free full lattice in `B ⊗[R] T`. -/
abbrev of (T : Type u) [AddCommGroup T] [Module R T] [Module.Free R T] [Module.Finite R T]
    (Ξ : Submodule A (B ⊗[R] T)) [Ξ.IsFullLattice B] [Module.Free A Ξ] : LatticePair.{u} R A B :=
  ⟨T, Ξ⟩

/-- Over the total fraction ring `B` of `A`, a submodule is a full lattice exactly when it is
finite over `A` and spans the ambient module over `B`. -/
theorem isFullLattice_iff [IsFractionRing A B] {V : Type*} [AddCommGroup V] [Module A V]
    [Module B V] [IsScalarTower A B V] {Ξ : Submodule A V} :
    Ξ.IsFullLattice B ↔ Module.Finite A Ξ ∧ Submodule.span B (Ξ : Set V) = ⊤ := by
  refine ⟨fun _ ↦ ⟨Submodule.IsLattice.finite B Ξ, Submodule.IsFullLattice.span_eq_top⟩,
    fun ⟨hfin, hspan⟩ ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 hfin
  exact Submodule.isFullLattice_span s.finite_toSet (by rwa [Submodule.span_span_of_tower] at hspan)

/-! ### Morphisms -/

/-- A morphism of lattice pairs `(T, Ξ) → (T', Ξ')`: an `R`-linear map `T → T'` whose scalar
extension to `B` carries `Ξ` into `Ξ'`. -/
@[ext]
structure Hom (X Y : LatticePair.{u} R A B) where
  /-- The underlying linear map. -/
  hom : X →ₗ[R] Y
  /-- The scalar extension of the linear map carries the lattice into the lattice. -/
  baseChange_mem_lattice {x : B ⊗[R] X} (hx : x ∈ X.lattice) : hom.baseChange B x ∈ Y.lattice

instance : Category (LatticePair.{u} R A B) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun hx ↦ by simpa using hx⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun hx ↦ by
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact g.baseChange_mem_lattice (f.baseChange_mem_lattice hx)⟩

variable {X Y Z : LatticePair.{u} R A B}

/-- Morphisms of lattice pairs agree when their linear maps on `T` agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

theorem hom_injective : Function.Injective (Hom.hom : (X ⟶ Y) → (X →ₗ[R] Y)) :=
  fun _ _ ↦ hom_ext

@[simp]
theorem hom_id (X : LatticePair.{u} R A B) : (𝟙 X : X ⟶ X).hom = LinearMap.id := (rfl)

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom ∘ₗ f.hom := (rfl)

/-- Bundle a linear map whose scalar extension carries lattice into lattice as a morphism. -/
abbrev ofHom (f : X →ₗ[R] Y) (hf : ∀ x ∈ X.lattice, f.baseChange B x ∈ Y.lattice) : X ⟶ Y :=
  ⟨f, hf _⟩

@[simp]
theorem hom_ofHom (f : X →ₗ[R] Y) (hf : ∀ x ∈ X.lattice, f.baseChange B x ∈ Y.lattice) :
    (ofHom f hf).hom = f := (rfl)

/-- An `R`-linear map `T → T'` underlies a morphism of lattice pairs `(T, Ξ) → (T', Ξ')` exactly
when its scalar extension carries `Ξ` into `Ξ'`. -/
theorem exists_hom_eq_iff {f : X →ₗ[R] Y} :
    (∃ g : X ⟶ Y, g.hom = f) ↔ ∀ x ∈ X.lattice, f.baseChange B x ∈ Y.lattice :=
  ⟨by rintro ⟨g, rfl⟩ x hx; exact g.baseChange_mem_lattice hx, fun h ↦ ⟨ofHom f h, rfl⟩⟩

/-- The scalar extension of a composite is the composite of the scalar extensions. -/
theorem baseChange_hom_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : B ⊗[R] X) :
    (f ≫ g).hom.baseChange B x = g.hom.baseChange B (f.hom.baseChange B x) := by
  simp [LinearMap.baseChange_comp]

/-- An isomorphism from a linear equivalence whose scalar extension maps the lattice of the source
onto that of the target. -/
def isoMk (e : X ≃ₗ[R] Y)
    (he : ∀ x, e.toLinearMap.baseChange B x ∈ Y.lattice ↔ x ∈ X.lattice) : X ≅ Y where
  hom := ofHom e.toLinearMap fun x hx ↦ (he x).2 hx
  inv := ofHom e.symm.toLinearMap fun y hy ↦ by
    simpa [← he, ← LinearEquiv.coe_baseChange, LinearEquiv.baseChange_symm] using hy
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

@[simp]
theorem isoMk_hom_hom (e : X ≃ₗ[R] Y)
    (he : ∀ x, e.toLinearMap.baseChange B x ∈ Y.lattice ↔ x ∈ X.lattice) :
    (isoMk e he).hom.hom = e.toLinearMap := (rfl)

@[simp]
theorem isoMk_inv_hom (e : X ≃ₗ[R] Y)
    (he : ∀ x, e.toLinearMap.baseChange B x ∈ Y.lattice ↔ x ∈ X.lattice) :
    (isoMk e he).inv.hom = e.symm.toLinearMap := (rfl)

/-- If the scalar extension of a linear equivalence maps the lattice of `X` onto that of `Y`, then
it satisfies the lattice condition of `TauCeti.LatticePair.isoMk`. -/
theorem baseChange_mem_lattice_iff_of_map_eq (e : X ≃ₗ[R] Y)
    (h : X.lattice.map ((e.toLinearMap.baseChange B).restrictScalars A) = Y.lattice)
    (x : B ⊗[R] X) : e.toLinearMap.baseChange B x ∈ Y.lattice ↔ x ∈ X.lattice := by
  rw [← h]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ Submodule.mem_map_of_mem hx⟩
  rw [← LinearEquiv.coe_baseChange] at hxy
  exact (e.baseChange R B _ _).injective hxy ▸ hy

/-- A morphism is an isomorphism exactly when its linear map is bijective and only vectors of the
source lattice land in the target lattice. Bijectivity alone does not suffice. -/
theorem isIso_iff (f : X ⟶ Y) : IsIso f ↔
    Function.Bijective f.hom ∧ ∀ x, f.hom.baseChange B x ∈ Y.lattice → x ∈ X.lattice := by
  refine ⟨fun _ ↦ ⟨?_, fun x hx ↦ ?_⟩, fun ⟨hf, hΞ⟩ ↦ ?_⟩
  · have h₁ := congr($(IsIso.hom_inv_id f).hom)
    have h₂ := congr($(IsIso.inv_hom_id f).hom)
    rw [hom_comp, hom_id] at h₁ h₂
    exact ⟨LinearMap.injective_of_comp_eq_id _ _ h₁, LinearMap.surjective_of_comp_eq_id _ _ h₂⟩
  · simpa [← baseChange_hom_comp_apply] using (inv f).baseChange_mem_lattice hx
  · exact (isoMk (LinearEquiv.ofBijective f.hom hf)
      fun x ↦ ⟨hΞ x, f.baseChange_mem_lattice⟩).isIso_hom

/-- The forgetful functor `(T, Ξ) ↦ T` to `R`-modules. Its body is exposed so that its objects
are the underlying modules by definition. -/
@[expose, simps]
def forget : LatticePair.{u} R A B ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R X
  map f := ModuleCat.ofHom f.hom

instance : (forget (R := R) (A := A) (B := B)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-! ### The lattice as a functor -/

/-- The `A`-linear map `Ξ → Ξ'` induced by a morphism: the restriction of its scalar extension. -/
def latticeMap (f : X ⟶ Y) : X.lattice →ₗ[A] Y.lattice :=
  ((f.hom.baseChange B).restrictScalars A).restrict fun _ hx ↦ f.baseChange_mem_lattice hx

@[simp]
theorem coe_latticeMap_apply (f : X ⟶ Y) (x : X.lattice) :
    (latticeMap f x : B ⊗[R] Y) = f.hom.baseChange B x := (rfl)

@[simp]
theorem latticeMap_id (X : LatticePair.{u} R A B) : latticeMap (𝟙 X) = LinearMap.id := by
  ext x
  simp

@[simp]
theorem latticeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    latticeMap (f ≫ g) = latticeMap g ∘ₗ latticeMap f := by
  ext x
  exact baseChange_hom_comp_apply f g x

/-- The lattice `(T, Ξ) ↦ Ξ` as a functor to `A`-modules. Its body is exposed so that its objects
are the lattices by definition. -/
@[expose, simps]
def latticeFunctor : LatticePair.{u} R A B ⥤ ModuleCat.{max w u} A where
  obj X := ModuleCat.of A X.lattice
  map f := ModuleCat.ofHom (latticeMap f)

/-- **The rank of the lattice.** If `R → B` and `A → B` have nonzero target, `Ξ` is free over `A`
of the rank of `T` over `R`. -/
theorem finrank_lattice [Nontrivial B] (X : LatticePair.{u} R A B) :
    finrank A X.lattice = finrank R X := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  have : Nontrivial R := (algebraMap R B).domain_nontrivial
  rw [← Module.finrank_baseChange (R := B), ← Module.finrank_baseChange (R := B) (S := R),
    (Submodule.rationalizationEquiv X.lattice).finrank_eq]

/-- The lattice `Ξ` is zero exactly when `T` is, provided `B` is nonzero. In particular the zero
submodule is never a lattice when `T ≠ 0`. -/
theorem lattice_eq_bot_iff [Nontrivial B] (X : LatticePair.{u} R A B) :
    X.lattice = ⊥ ↔ Subsingleton X := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  have : Nontrivial R := (algebraMap R B).domain_nontrivial
  rw [← Module.finrank_eq_zero_iff_of_free (R := R), ← finrank_lattice,
    Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot]

/-- **Rank zero.** The lattice of a lattice pair on the zero module is the zero submodule. -/
theorem lattice_eq_bot [Subsingleton X] : X.lattice = ⊥ :=
  have : Subsingleton (B ⊗[R] X) := (TensorProduct.comm R B X).toEquiv.subsingleton
  Subsingleton.elim _ _

/-- For `T = R`, the zero submodule of `B ⊗[R] R ≃ B` is not a lattice when `B` is nonzero. -/
theorem not_isFullLattice_bot [Nontrivial B] :
    ¬ (⊥ : Submodule A (B ⊗[R] R)).IsFullLattice B := by
  intro h
  have h := h.span_eq_top
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at h
  have : Subsingleton (B ⊗[R] R) := Submodule.subsingleton_iff B |>.1 (subsingleton_of_bot_eq_top h)
  exact not_subsingleton B (TensorProduct.rid R B).symm.toEquiv.subsingleton

end General

/-! ### The standard pair -/

section Standard

variable (R : Type r) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- The **standard lattice** in `B ⊗[R] T`: the image of `A ⊗[R] T`. -/
def standardLattice (T : Type*) [AddCommGroup T] [Module R T] : Submodule A (B ⊗[R] T) :=
  LinearMap.range (AlgebraTensorModule.rTensor R T (Algebra.linearMap A B))

variable {T : Type*} [AddCommGroup T] [Module R T]

theorem tmul_mem_standardLattice (a : A) (t : T) :
    algebraMap A B a ⊗ₜ[R] t ∈ standardLattice R A B T :=
  ⟨a ⊗ₜ t, by simp⟩

/-- The standard lattice is the `A`-span of the vectors `1 ⊗ t`. -/
theorem standardLattice_eq_span :
    standardLattice R A B T = Submodule.span A (Set.range fun t : T ↦ (1 : B) ⊗ₜ[R] t) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a t =>
      have h : algebraMap A B a ⊗ₜ[R] t = a • ((1 : B) ⊗ₜ[R] t) := by
        rw [smul_tmul', Algebra.algebraMap_eq_smul_one]
      simpa [h] using Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self t))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨t, rfl⟩
    simpa using tmul_mem_standardLattice R A B 1 t

/-- The standard lattice is the `A`-span of the scalar extension of any `R`-basis of `T`. -/
theorem standardLattice_eq_span_baseChange {ι : Type*} (b : Basis ι R T) :
    standardLattice R A B T = Submodule.span A (Set.range (b.baseChange B)) := by
  rw [standardLattice_eq_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨t, rfl⟩
    induction b.mem_span t using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      exact Submodule.subset_span (Set.mem_range.2 ⟨i, by simp⟩)
    | zero => simp
    | add x y _ _ hx hy => simpa [tmul_add] using add_mem hx hy
    | smul c x _ hx =>
      simpa [tmul_smul, algebraMap_smul] using Submodule.smul_mem _ (algebraMap R A c) hx
  · rintro _ ⟨i, rfl⟩
    exact ⟨b i, by simp⟩

/-- If `A → B` is injective and `T` is flat, the standard lattice is `A ⊗[R] T`. -/
noncomputable def standardLatticeEquiv [FaithfulSMul A B] [Module.Flat R T] :
    A ⊗[R] T ≃ₗ[A] standardLattice R A B T :=
  LinearEquiv.ofInjective (AlgebraTensorModule.rTensor R T (Algebra.linearMap A B))
    (Module.Flat.rTensor_preserves_injective_linearMap
      ((Algebra.linearMap A B).restrictScalars R) (FaithfulSMul.algebraMap_injective A B))

@[simp]
theorem coe_standardLatticeEquiv_tmul [FaithfulSMul A B] [Module.Flat R T] (a : A) (t : T) :
    (standardLatticeEquiv R A B (a ⊗ₜ[R] t) : B ⊗[R] T) = algebraMap A B a ⊗ₜ[R] t := (rfl)

/-- The scalar extension of a linear map carries the standard lattice into the standard
lattice. -/
theorem baseChange_mem_standardLattice {T' : Type*} [AddCommGroup T'] [Module R T']
    (f : T →ₗ[R] T') {x : B ⊗[R] T} (hx : x ∈ standardLattice R A B T) :
    f.baseChange B x ∈ standardLattice R A B T' := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.inductionOn with
  | tmul a t => simpa using tmul_mem_standardLattice R A B a (f t)
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

variable [IsFractionRing A B]

instance isFullLattice_standardLattice [Module.Free R T] [Module.Finite R T] :
    (standardLattice R A B T).IsFullLattice B := by
  rw [standardLattice_eq_span_baseChange R A B (Module.Free.chooseBasis R T)]
  infer_instance

instance free_standardLattice [Module.Free R T] : Module.Free A (standardLattice R A B T) :=
  Module.Free.of_equiv (standardLatticeEquiv R A B)

/-- The **standard pair** `(T, A ⊗[R] T)` on a finite free `R`-module `T`. -/
noncomputable abbrev standard (T : Type u) [AddCommGroup T] [Module R T] [Module.Free R T]
    [Module.Finite R T] : LatticePair.{u} R A B :=
  of T (standardLattice R A B T)

@[simp]
theorem lattice_standard (T : Type u) [AddCommGroup T] [Module R T] [Module.Free R T]
    [Module.Finite R T] : (standard R A B T).lattice = standardLattice R A B T := (rfl)

/-- Morphisms between standard pairs are all `R`-linear maps. -/
noncomputable def standardHomEquiv (T T' : Type u) [AddCommGroup T] [Module R T] [Module.Free R T]
    [Module.Finite R T] [AddCommGroup T'] [Module R T'] [Module.Free R T'] [Module.Finite R T'] :
    (standard R A B T ⟶ standard R A B T') ≃ (T →ₗ[R] T') where
  toFun f := f.hom
  invFun f := ofHom f fun _ hx ↦ baseChange_mem_standardLattice R A B f hx
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem standardHomEquiv_apply (T T' : Type u) [AddCommGroup T] [Module R T] [Module.Free R T]
    [Module.Finite R T] [AddCommGroup T'] [Module R T'] [Module.Free R T'] [Module.Finite R T']
    (f : standard R A B T ⟶ standard R A B T') : standardHomEquiv R A B T T' f = f.hom := (rfl)

end Standard

/-! ### Comparison with the standard lattice -/

section Bounds

variable {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]

/-- If `B` is obtained from `A` by inverting `ξ`, any two full lattices `L` and `M` in a
`B`-module satisfy `ξⁿ L ⊆ M ⊆ ξ⁻ⁿ L` for some `n`. Here `u` is `ξ` as a unit of `B`. -/
theorem exists_zpow_smul_le_and_le {V : Type*} [AddCommGroup V] [Module A V] [Module B V]
    [IsScalarTower A B V] (ξ : A) [IsLocalization.Away ξ B] {u : Bˣ} (hu : (u : B) = algebraMap A B ξ)
    (L M : Submodule A V) [L.IsFullLattice B] [M.IsFullLattice B] :
    ∃ n : ℕ, u ^ (n : ℤ) • L ≤ M ∧ M ≤ u ^ (-n : ℤ) • L := by
  have key (P Q : Submodule A V) [P.IsFullLattice B] [Q.IsFullLattice B] :
      ∃ n : ℕ, ∀ x ∈ P, ξ ^ n • x ∈ Q := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Submodule.FG.exists_smul_mem_of_le_span (F := B)
      (Submonoid.powers ξ) (M := Q) (Submodule.IsLattice.fg B P)
      (by simp [Submodule.IsFullLattice.span_eq_top])
    exact ⟨n, hn⟩
  have hpow (n : ℕ) (x : V) : u ^ n • x = ξ ^ n • x := by
    rw [Units.smul_def, Units.val_pow_eq_pow_val, hu, ← map_pow, algebraMap_smul]
  obtain ⟨a, ha⟩ := key L M
  obtain ⟨b, hb⟩ := key M L
  refine ⟨a + b, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := M.smul_mem (ξ ^ b) (ha x hx)
    rwa [smul_smul, ← pow_add, add_comm, ← hpow, ← zpow_natCast] at h
  · refine ⟨u ^ (a + b) • x, ?_, ?_⟩
    · rw [hpow, pow_add, mul_smul]
      exact L.smul_mem _ (hb x hx)
    · rw [zpow_neg, zpow_natCast]
      exact inv_smul_smul (u ^ (a + b)) x

/-- **Every lattice is squeezed between multiples of the standard lattice.** If `B` is the total
fraction ring of `A` and is obtained by inverting `ξ`, then the lattice `Ξ` of a lattice pair
satisfies `ξⁿ Ξ₀ ⊆ Ξ ⊆ ξ⁻ⁿ Ξ₀` for some `n`, where `Ξ₀` is the standard lattice. Here `u` is `ξ` as
a unit of `B`. -/
theorem exists_zpow_smul_standardLattice_le {R : Type r} [CommRing R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [IsFractionRing A B] (ξ : A) [IsLocalization.Away ξ B] {u : Bˣ}
    (hu : (u : B) = algebraMap A B ξ) (X : LatticePair.{u} R A B) :
    ∃ n : ℕ, u ^ (n : ℤ) • standardLattice R A B X ≤ X.lattice ∧
      X.lattice ≤ u ^ (-n : ℤ) • standardLattice R A B X :=
  exists_zpow_smul_le_and_le ξ hu _ _

end Bounds

/-! ### Rank-one pairs -/

section Line

variable (R : Type u) (A : Type v) {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B]

/-- The basis `u ⊗ 1` of `B ⊗[R] R`, for a unit `u` of `B`. -/
private noncomputable def lineBasis (u : Bˣ) : Basis Unit B (B ⊗[R] R) :=
  ((Basis.singleton Unit R).baseChange B).unitsSMul fun _ ↦ u

private theorem range_lineBasis (u : Bˣ) :
    Set.range (lineBasis R u) = {(u : B) ⊗ₜ[R] (1 : R)} := by
  simp [lineBasis, Set.range_unique, Basis.unitsSMul_apply, Units.smul_def, smul_tmul']

variable [IsFractionRing A B]

/-- The `A`-span of `u ⊗ 1` is a full lattice in `B ⊗[R] R`, for a unit `u` of `B`. -/
instance isFullLattice_span_unit_tmul_one (u : Bˣ) :
    (Submodule.span A {(u : B) ⊗ₜ[R] (1 : R)}).IsFullLattice B := by
  rw [← range_lineBasis]
  infer_instance

/-- The `A`-span of `u ⊗ 1` in `B ⊗[R] R` is a free `A`-module, for a unit `u` of `B`. -/
instance free_span_unit_tmul_one (u : Bˣ) :
    Module.Free A (Submodule.span A {(u : B) ⊗ₜ[R] (1 : R)}) := by
  rw [← range_lineBasis]
  exact .of_basis (.span ((LinearIndependent.iff_fractionRing A B).2 (lineBasis R u).linearIndependent))

/-- The rank-one pair `(R, u A)`, for a unit `u` of `B`: the lattice is the `A`-span of `u ⊗ 1` in
`B ⊗[R] R ≃ B`. For `A = B_dR⁺`, `B = B_dR` and `u = ξⁿ`, it is `(ℤ_p, ξⁿ B_dR⁺)`. -/
noncomputable abbrev line (u : Bˣ) : LatticePair.{u} R A B :=
  of R (Submodule.span A {(u : B) ⊗ₜ[R] (1 : R)})

@[simp]
theorem lattice_line (u : Bˣ) :
    (line R A u).lattice = Submodule.span A {(u : B) ⊗ₜ[R] (1 : R)} := (rfl)

omit [IsFractionRing A B] in
/-- Under `B ⊗[R] R ≃ B`, membership in the lattice `A (u ⊗ 1)` is membership in `u A`. -/
theorem tmul_mem_span_unit_tmul_one_iff (u : Bˣ) (b : B) (c : R) :
    b ⊗ₜ[R] c ∈ Submodule.span A {(u : B) ⊗ₜ[R] (1 : R)} ↔
      ∃ a : A, algebraMap A B a * u = b * algebraMap R B c := by
  rw [Submodule.mem_span_singleton]
  refine exists_congr fun a ↦ ?_
  rw [← (TensorProduct.AlgebraTensorModule.rid R B B).injective.eq_iff]
  simp [smul_tmul', Algebra.smul_def, mul_comm b]

/-- The lattices of `(R, u A)` and `(R, u' A)` agree exactly when `u'` is `u` times a unit
of `A`. -/
theorem lattice_line_eq_iff (u u' : Bˣ) :
    (line R A u).lattice = (line R A u').lattice ↔ ∃ a : Aˣ, algebraMap A B a * u = u' := by
  have hinj : Function.Injective (algebraMap A B) := IsFractionRing.injective A B
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · have h₁ : (u' : B) ⊗ₜ[R] (1 : R) ∈ (line R A u).lattice :=
      h ▸ Submodule.mem_span_singleton_self _
    have h₂ : (u : B) ⊗ₜ[R] (1 : R) ∈ (line R A u').lattice :=
      h ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := (tmul_mem_span_unit_tmul_one_iff R A u _ _).1 h₁
    obtain ⟨b, hb⟩ := (tmul_mem_span_unit_tmul_one_iff R A u' _ _).1 h₂
    rw [map_one, mul_one] at ha hb
    have hab : a * b = 1 := hinj <| u.isUnit.mul_right_cancel <| by
      rw [map_mul, mul_right_comm, ha, mul_comm, hb, map_one, one_mul]
    exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, ha⟩
  · have h : (u' : B) ⊗ₜ[R] (1 : R) = a • ((u : B) ⊗ₜ[R] (1 : R)) := by
      rw [← ha, Units.smul_def, smul_tmul', Algebra.smul_def]
    rw [lattice_line, lattice_line, h, Submodule.span_singleton_group_smul_eq]

variable [Algebra R A] [IsScalarTower R A B]

variable (B) in
omit [IsFractionRing A B] in
/-- The standard lattice of `T = R` is the lattice `A (1 ⊗ 1)`. -/
theorem standardLattice_self :
    standardLattice R A B R = Submodule.span A {((1 : Bˣ) : B) ⊗ₜ[R] (1 : R)} := by
  rw [standardLattice_eq_span_baseChange R A B (Basis.singleton Unit R)]
  simp [Set.range_unique]

/-- **A nonstandard pair.** If `ξ ∈ A` is a unit `u` in `B` but not a unit in `A`, then the pair
`(R, ξ⁻¹ A)` is not isomorphic to the standard pair `(R, A)`. -/
theorem isEmpty_iso_line_inv {ξ : A} (hξ : ¬ IsUnit ξ) {u : Bˣ} (hu : (u : B) = algebraMap A B ξ) :
    IsEmpty (line R A u⁻¹ ≅ standard R A B R) := by
  refine ⟨fun e ↦ hξ ?_⟩
  -- The isomorphism is multiplication by a unit `c` of `R`, and `ξ⁻¹ c` lies in `A`.
  let f : R →ₗ[R] R := e.hom.hom
  let g : R →ₗ[R] R := e.inv.hom
  have hc : IsUnit (f 1) := by
    have h : g (f 1) = 1 := LinearMap.congr_fun congr($(e.hom_inv_id).hom) (1 : R)
    refine .of_mul_eq_one (g 1) ?_
    rwa [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h : f.baseChange B (((u⁻¹ : Bˣ) : B) ⊗ₜ[R] (1 : R)) ∈ standardLattice R A B R :=
    e.hom.baseChange_mem_lattice (Submodule.mem_span_singleton_self _)
  rw [LinearMap.baseChange_tmul, standardLattice_self, tmul_mem_span_unit_tmul_one_iff] at h
  obtain ⟨a, ha⟩ := h
  refine isUnit_of_mul_isUnit_left (y := a) ?_
  have : ξ * a = algebraMap R A (f 1) := IsFractionRing.injective A B <| by
    rw [Units.val_one, mul_one] at ha
    rw [map_mul, ← hu, ha, Units.mul_inv_cancel_left, ← IsScalarTower.algebraMap_apply]
  exact this ▸ hc.map _

end Line

end LatticePair

end TauCeti
