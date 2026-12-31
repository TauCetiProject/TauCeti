/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Isocrystal.Monodromy.Basic

/-!
# `(φ, N)`-modules with a lattice

Let `L` be a field with an automorphism `σ` fixing a coefficient ring `E`, let `c ∈ L`, and let
`B` be an `L`-algebra which is also an algebra over a commutative ring `A`. A
*`(φ, N)`-module with a lattice* is a finite isocrystal `M` over `(L, σ)`, that is a
finite-dimensional `L`-vector space with a bijective `σ`-semilinear Frobenius `φ`, together with

* an `L`-linear monodromy `N : M → M` satisfying `N φ = c φ N`, and
* a free full `A`-lattice `Λ` in `B ⊗[L] M`: a finitely generated free `A`-submodule whose
  `B`-span is `B ⊗[L] M` and in which `A`-linearly independent families stay `B`-linearly
  independent (Mathlib's `Submodule.IsFullLattice`).

A morphism is an `L`-linear map commuting with `φ` and `N` whose scalar extension
`B ⊗[L] M → B ⊗[L] M'` carries `Λ` into `Λ'`.

The motivating case is that of Colmez and Nizioł's filtered `(φ, N)`-modules over `C`: `L` is the
maximal unramified extension `Fⁿʳ` of `F = W(k)[1/p]` with its Frobenius, `c = p`,
`A = B_dR⁺` and `B = B_dR` its fraction field. Over `C` there is no Galois action and no
filtration on `M` itself; the de Rham lattice `Λ` replaces the Hodge filtration, which over a
discretely valued `K` would be recovered as `Λ = Fil⁰ (B_dR ⊗ M_K)`. Gluing `M` with `Λ` produces
a vector bundle on the Fargues–Fontaine curve, and the nonnegativity of its slopes is the
acyclicity condition of Colmez–Nizioł. Here `A` and `B` are arbitrary rings; the specialization
to Mathlib's `BDeRhamPlus` and `BDeRham` over `ℂ_p` is `TauCeti.DeRhamPhiNModule`.

The lattice recovers its ambient module after scalar extension: the map
`B ⊗[A] Λ → B ⊗[L] M` is an isomorphism (`Submodule.rationalizationEquiv`), natural in
morphisms. Consequently, when `B` is nontrivial, `Λ` has rank `dim_L M`, and `Λ = 0` exactly when
`M = 0`. When `B` is a field and `A → B` is injective, on the unit isocrystal `L`, with `φ = σ` and
`N = 0`, the `A`-span of `u ⊗ 1` is a lattice for every unit `u` of `B`, and two such lattices agree
exactly when the units differ by a unit of `A`; for `A = B_dR⁺` and `u = tᵐ` this separates the
lattices `tᵐ B_dR⁺` for different `m`.

## Main definitions

* `TauCeti.PhiNLatticeModule σ c A B`: the category of `(φ, N)`-modules with a lattice.
* `TauCeti.PhiNLatticeModule.of`: bundle a vector space with Frobenius, monodromy and a lattice.
* `TauCeti.PhiNLatticeModule.latticeMap f`: the `A`-linear map `Λ → Λ'` induced by a morphism.
* `TauCeti.PhiNLatticeModule.latticeFunctor`: the lattice as a functor to `A`-modules.
* `TauCeti.PhiNLatticeModule.isoMk`: an isomorphism from a linear equivalence matching the
  lattices.
* `TauCeti.PhiNLatticeModule.zeroMonodromy M`: the module `M` with its monodromy replaced by zero.
* `TauCeti.PhiNLatticeModule.trivialLine u`: the unit isocrystal with the lattice spanned by
  `u ⊗ 1`.

## Main results

* `TauCeti.PhiNLatticeModule.hom_ext`: a morphism is determined by its `L`-linear map; the
  forgetful functor `TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal` is faithful.
* `TauCeti.PhiNLatticeModule.isIso_iff`: a morphism is an isomorphism iff it is bijective and
  its scalar extension maps the source lattice onto the target lattice.
* `TauCeti.PhiNLatticeModule.rationalizationEquiv_comp_baseChange_latticeMap`: the isomorphism
  `B ⊗[A] Λ ≃ B ⊗[L] M` is natural.
* `TauCeti.PhiNLatticeModule.isNilpotent_monodromy`: the monodromy is nilpotent if `L` is
  algebraic over a subring `E` and `c` is an element of `E` which is not a root of unity.
* `TauCeti.PhiNLatticeModule.finrank_lattice`: the lattice has rank `dim_L M`.
* `TauCeti.PhiNLatticeModule.lattice_eq_bot_iff`: the lattice is zero exactly when `M` is.
* `TauCeti.PhiNLatticeModule.lattice_trivialLine_eq_iff`: the lattices `A (u ⊗ 1)` and
  `A (u' ⊗ 1)` agree exactly when `u' = a u` for a unit `a` of `A`.
* `TauCeti.PhiNLatticeModule.lattice_trivialLine_zpow_inj`: for a nonzero nonunit `ϖ` of `A` with
  image `t`, the lattices `A (tᵐ ⊗ 1)`, `m ∈ ℤ`, are pairwise distinct.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §10.1.
-/

public section

open CategoryTheory Module TensorProduct
open scoped TauCeti.FiniteIsocrystal

universe u v w

namespace TauCeti

section

variable {E L : Type*} [CommRing E] [Field L] [Algebra E L]

/-- A **`(φ, N)`-module with a lattice** over `(L, σ)`, for a scalar `c : L` and rings `A`, `B`
with `B` an algebra over both `A` and `L`: a finite isocrystal `M` (a finite-dimensional
`L`-vector space with a bijective `σ`-semilinear Frobenius `φ`), a linear monodromy `N` with
`N φ = c φ N`, and a free full `A`-lattice in `B ⊗[L] M`. For `L = Fⁿʳ`, `c = p`, `A = B_dR⁺` and
`B = B_dR`, these are Colmez and Nizioł's filtered `(φ, N)`-modules over `C`. -/
structure PhiNLatticeModule (σ : L ≃ₐ[E] L) (c : L) (A : Type v) (B : Type w) [CommRing A]
    [CommRing B] [Algebra A B] [Algebra L B] extends FiniteIsocrystal.{u} σ where
  /-- The monodromy operator. -/
  monodromy : Module.End L toModuleCat
  /-- The Frobenius–monodromy relation `N φ = c φ N`. -/
  monodromy_frobenius (x : toModuleCat) : monodromy (frobenius x) = c • frobenius (monodromy x)
  /-- The lattice in the scalar extension `B ⊗[L] M`. -/
  lattice : Submodule A (B ⊗[L] toModuleCat)
  /-- The lattice is a full lattice: finitely generated, `A`-linearly independent families in it
  are `B`-linearly independent, and it spans `B ⊗[L] M` over `B`. -/
  [isFullLattice : lattice.IsFullLattice B]
  /-- The lattice is a free `A`-module. -/
  [free : Module.Free A lattice]

end

namespace PhiNLatticeModule

attribute [instance] isFullLattice free

section General

variable {E L : Type*} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra A B] [Algebra L B]

instance : CoeSort (PhiNLatticeModule.{u} σ c A B) (Type u) := ⟨fun M => M.toModuleCat⟩

/-- The lattice of a `(φ, N)`-module with a lattice is a finite `A`-module. -/
instance (M : PhiNLatticeModule.{u} σ c A B) : Module.Finite A M.lattice :=
  Submodule.IsLattice.finite B M.lattice

/-- Bundle a finite-dimensional vector space with a bijective `σ`-semilinear Frobenius `Φ`, a
monodromy `N` with `N Φ = c Φ N` and a free full lattice in `B ⊗[L] V`. -/
abbrev of (σ : L ≃ₐ[E] L) (c : L) (V : Type u) [AddCommGroup V] [Module L V]
    [Module.Finite L V] (Φ : V →ₛₗ[(σ : L →+* L)] V) (hΦ : Function.Bijective Φ)
    (N : Module.End L V) (hN : ∀ x, N (Φ x) = c • Φ (N x)) (Λ : Submodule A (B ⊗[L] V))
    [Λ.IsFullLattice B] [Module.Free A Λ] : PhiNLatticeModule.{u} σ c A B where
  toFiniteIsocrystal := FiniteIsocrystal.of σ V Φ hΦ
  monodromy := N
  monodromy_frobenius := hN
  lattice := Λ

/-! ### Morphisms -/

/-- A morphism of `(φ, N)`-modules with a lattice: a linear map intertwining the Frobenii and the
monodromies whose scalar extension to `B` carries the lattice of the source into that of the
target. -/
@[ext]
structure Hom (M M' : PhiNLatticeModule.{u} σ c A B) where
  /-- The underlying linear map. -/
  hom : M →ₗ[L] M'
  /-- The linear map intertwines the Frobenii. -/
  hom_frobenius (x : M) : hom (M.frobenius x) = M'.frobenius (hom x)
  /-- The linear map intertwines the monodromies. -/
  hom_monodromy (x : M) : hom (M.monodromy x) = M'.monodromy (hom x)
  /-- The scalar extension of the linear map carries the lattice into the lattice. -/
  baseChange_mem_lattice {x : B ⊗[L] M} (hx : x ∈ M.lattice) : hom.baseChange B x ∈ M'.lattice

attribute [simp] Hom.hom_frobenius Hom.hom_monodromy

instance : Category (PhiNLatticeModule.{u} σ c A B) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun hx => by simpa using hx⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x => by simp, fun x => by simp, fun hx => by
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact g.baseChange_mem_lattice (f.baseChange_mem_lattice hx)⟩

variable {M M' M'' : PhiNLatticeModule.{u} σ c A B}

/-- Morphisms of `(φ, N)`-modules with a lattice are determined by their underlying linear
maps. -/
@[ext]
theorem hom_ext {f g : M ⟶ M'} (h : f.hom = g.hom) : f = g := Hom.ext h

theorem hom_injective : Function.Injective (Hom.hom : (M ⟶ M') → (M →ₗ[L] M')) :=
  fun _ _ => hom_ext

@[simp]
theorem hom_id (M : PhiNLatticeModule.{u} σ c A B) : (𝟙 M : M ⟶ M).hom = LinearMap.id := (rfl)

@[simp]
theorem hom_comp (f : M ⟶ M') (g : M' ⟶ M'') : (f ≫ g).hom = g.hom ∘ₗ f.hom := (rfl)

/-- Bundle a linear map intertwining the Frobenii and monodromies, whose scalar extension carries
lattice into lattice, as a morphism. -/
abbrev ofHom (f : M →ₗ[L] M') (hφ : ∀ x, f (M.frobenius x) = M'.frobenius (f x))
    (hN : ∀ x, f (M.monodromy x) = M'.monodromy (f x))
    (hΛ : ∀ x ∈ M.lattice, f.baseChange B x ∈ M'.lattice) : M ⟶ M' :=
  ⟨f, hφ, hN, hΛ _⟩

@[simp]
theorem hom_ofHom (f : M →ₗ[L] M') (hφ : ∀ x, f (M.frobenius x) = M'.frobenius (f x))
    (hN : ∀ x, f (M.monodromy x) = M'.monodromy (f x))
    (hΛ : ∀ x ∈ M.lattice, f.baseChange B x ∈ M'.lattice) : (ofHom f hφ hN hΛ).hom = f := (rfl)

/-- The scalar extension of a composite is the composite of the scalar extensions. -/
theorem baseChange_hom_comp_apply (f : M ⟶ M') (g : M' ⟶ M'') (x : B ⊗[L] M) :
    (f ≫ g).hom.baseChange B x = g.hom.baseChange B (f.hom.baseChange B x) := by
  simp [LinearMap.baseChange_comp]

@[simp]
theorem ofHom_hom (f : M ⟶ M') :
    ofHom f.hom f.hom_frobenius f.hom_monodromy (fun _ hx => f.baseChange_mem_lattice hx) = f :=
  (rfl)

/-- An isomorphism from a linear equivalence intertwining the Frobenii and the monodromies whose
scalar extension maps the lattice of the source onto that of the target. -/
def isoMk (e : M ≃ₗ[L] M') (hφ : ∀ x, e (M.frobenius x) = M'.frobenius (e x))
    (hN : ∀ x, e (M.monodromy x) = M'.monodromy (e x))
    (hΛ : ∀ x, e.toLinearMap.baseChange B x ∈ M'.lattice ↔ x ∈ M.lattice) : M ≅ M' where
  hom := ofHom e.toLinearMap hφ hN fun x hx => (hΛ x).2 hx
  inv := ofHom e.symm.toLinearMap (fun y => e.injective (by simp [hφ]))
    (fun y => e.injective (by simp [hN])) fun y hy => by
      simpa [← hΛ, ← LinearEquiv.coe_baseChange, LinearEquiv.baseChange_symm] using hy
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

@[simp]
theorem isoMk_hom_hom (e : M ≃ₗ[L] M') (hφ : ∀ x, e (M.frobenius x) = M'.frobenius (e x))
    (hN : ∀ x, e (M.monodromy x) = M'.monodromy (e x))
    (hΛ : ∀ x, e.toLinearMap.baseChange B x ∈ M'.lattice ↔ x ∈ M.lattice) :
    (isoMk e hφ hN hΛ).hom.hom = e.toLinearMap := (rfl)

@[simp]
theorem isoMk_inv_hom (e : M ≃ₗ[L] M') (hφ : ∀ x, e (M.frobenius x) = M'.frobenius (e x))
    (hN : ∀ x, e (M.monodromy x) = M'.monodromy (e x))
    (hΛ : ∀ x, e.toLinearMap.baseChange B x ∈ M'.lattice ↔ x ∈ M.lattice) :
    (isoMk e hφ hN hΛ).inv.hom = e.symm.toLinearMap := (rfl)

/-- If the scalar extension of a linear equivalence maps the lattice of `M` onto that of `M'`,
then a vector of `B ⊗[L] M` lies in the lattice of `M` exactly when its image lies in that of
`M'`: the lattice condition of `TauCeti.PhiNLatticeModule.isoMk`. -/
theorem baseChange_mem_lattice_iff_of_map_eq (e : M ≃ₗ[L] M')
    (h : M.lattice.map ((e.toLinearMap.baseChange B).restrictScalars A) = M'.lattice)
    (x : B ⊗[L] M) : e.toLinearMap.baseChange B x ∈ M'.lattice ↔ x ∈ M.lattice := by
  rw [← h]
  refine ⟨fun ⟨y, hy, hxy⟩ => ?_, fun hx => Submodule.mem_map_of_mem hx⟩
  rw [← LinearEquiv.coe_baseChange] at hxy
  exact (e.baseChange L B _ _).injective hxy ▸ hy

/-- A morphism is an isomorphism iff its linear map is bijective and its scalar extension maps
the lattice of the source onto that of the target, that is, only vectors of the source lattice
land in the target lattice. Bijectivity alone does not suffice, as the target lattice may strictly
contain the image of the source lattice. -/
theorem isIso_iff (f : M ⟶ M') : IsIso f ↔
    Function.Bijective f.hom ∧ ∀ x, f.hom.baseChange B x ∈ M'.lattice → x ∈ M.lattice := by
  refine ⟨fun _ => ⟨?_, fun x hx => ?_⟩, fun ⟨hf, hΛ⟩ => ?_⟩
  · have h₁ := congr($(IsIso.hom_inv_id f).hom)
    have h₂ := congr($(IsIso.inv_hom_id f).hom)
    rw [hom_comp, hom_id] at h₁ h₂
    exact ⟨LinearMap.injective_of_comp_eq_id _ _ h₁, LinearMap.surjective_of_comp_eq_id _ _ h₂⟩
  · simpa [← baseChange_hom_comp_apply] using (inv f).baseChange_mem_lattice hx
  · let e := LinearEquiv.ofBijective f.hom hf
    exact (isoMk e f.hom_frobenius f.hom_monodromy
      fun x => ⟨hΛ x, f.baseChange_mem_lattice⟩).isIso_hom

/-- The forgetful functor to finite isocrystals, forgetting the monodromy and the lattice. Its
body is exposed so that its objects are the underlying finite isocrystals by definition. -/
@[expose, simps]
def forgetToFiniteIsocrystal : PhiNLatticeModule.{u} σ c A B ⥤ FiniteIsocrystal.{u} σ where
  obj M := M.toFiniteIsocrystal
  map f := FiniteIsocrystal.ofHom f.hom f.hom_frobenius

instance : (forgetToFiniteIsocrystal (σ := σ) (c := c) (A := A) (B := B)).Faithful where
  map_injective h := hom_ext (congrArg FiniteIsocrystal.Hom.hom h)

/-! ### Nilpotence of the monodromy -/

/-- **The monodromy is nilpotent** if `E → L` is injective, `L` is algebraic over `E`, and `c` is
the image of an element of `E` which is not a root of unity. -/
theorem isNilpotent_monodromy [FaithfulSMul E L] [Algebra.IsAlgebraic E L] {e : E}
    (he : ¬IsOfFinOrder e) (hc : algebraMap E L e = c) (M : PhiNLatticeModule.{u} σ c A B) :
    IsNilpotent M.monodromy :=
  ⟨_, pow_finrank_eq_zero_of_frobenius_monodromy_of_isAlgebraic (φ := M.frobeniusEquiv) he
    fun x ↦ by simpa [hc] using M.monodromy_frobenius x⟩

/-! ### Forgetting the monodromy -/

/-- The `(φ, N)`-module with a lattice obtained from `M` by replacing its monodromy by zero. -/
abbrev zeroMonodromy (M : PhiNLatticeModule.{u} σ c A B) : PhiNLatticeModule.{u} σ c A B where
  __ := M
  monodromy := 0
  monodromy_frobenius _ := by simp

/-! ### The lattice and its scalar extension -/

/-- The `A`-linear map between lattices induced by a morphism: the restriction of its scalar
extension `B ⊗[L] M → B ⊗[L] M'`. -/
def latticeMap (f : M ⟶ M') : M.lattice →ₗ[A] M'.lattice :=
  ((f.hom.baseChange B).restrictScalars A).restrict fun _ hx => f.baseChange_mem_lattice hx

@[simp]
theorem coe_latticeMap_apply (f : M ⟶ M') (x : M.lattice) :
    (latticeMap f x : B ⊗[L] M') = f.hom.baseChange B x := (rfl)

@[simp]
theorem latticeMap_id (M : PhiNLatticeModule.{u} σ c A B) :
    latticeMap (𝟙 M) = LinearMap.id := by
  ext x
  simp

@[simp]
theorem latticeMap_comp (f : M ⟶ M') (g : M' ⟶ M'') :
    latticeMap (f ≫ g) = latticeMap g ∘ₗ latticeMap f := by
  ext x
  exact baseChange_hom_comp_apply f g x

/-- The lattice as a functor to `A`-modules. Its body is exposed so that its objects are the
lattices by definition. -/
@[expose, simps]
def latticeFunctor : PhiNLatticeModule.{u} σ c A B ⥤ ModuleCat.{max w u} A where
  obj M := ModuleCat.of A M.lattice
  map f := ModuleCat.ofHom (latticeMap f)

/-- **The lattice recovers its ambient module, naturally.** The isomorphism
`B ⊗[A] Λ ≃ B ⊗[L] M` of `Submodule.rationalizationEquiv` intertwines the scalar extension of the
lattice map of a morphism with the scalar extension of its linear map. -/
theorem rationalizationEquiv_comp_baseChange_latticeMap (f : M ⟶ M') :
    (Submodule.rationalizationEquiv M'.lattice).toLinearMap ∘ₗ (latticeMap f).baseChange B =
      f.hom.baseChange B ∘ₗ (Submodule.rationalizationEquiv M.lattice).toLinearMap := by
  ext x
  simp

variable [Nontrivial B]

/-- **The rank of the lattice.** If `B` is nontrivial, the lattice of `M` is free of rank
`dim_L M`. -/
theorem finrank_lattice (M : PhiNLatticeModule.{u} σ c A B) :
    finrank A M.lattice = finrank L M := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  rw [← Module.finrank_baseChange (R := B), ← Module.finrank_baseChange (R := B) (S := L),
    (Submodule.rationalizationEquiv M.lattice).finrank_eq]

/-- The lattice is zero exactly when the underlying vector space is, provided `B` is
nontrivial. -/
theorem lattice_eq_bot_iff (M : PhiNLatticeModule.{u} σ c A B) :
    M.lattice = ⊥ ↔ Subsingleton M := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  rw [← Module.finrank_eq_zero_iff_of_free (R := L), ← finrank_lattice,
    Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot]

end General

/-! ### The unit isocrystal with a rank-one lattice -/

section Unit

variable {E : Type*} [CommRing E] {L : Type u} [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {A : Type v} {B : Type w} [CommRing A] [Field B] [Algebra A B] [Algebra L B] [FaithfulSMul A B]

/-- The `A`-span of `u ⊗ 1` is a full lattice in `B ⊗[L] L`, for a unit `u` of `B`: it is the
span of the basis `1 ⊗ 1` scaled by `u`. -/
instance isFullLattice_span_unit_tmul_one (u : Bˣ) :
    (Submodule.span A {(u : B) ⊗ₜ[L] (1 : L)}).IsFullLattice B :=
  Submodule.isFullLattice_span_singleton A <| by
    simpa [Set.range_unique, Basis.unitsSMul_apply, Units.smul_def, smul_tmul'] using
      (((Basis.singleton Unit L).baseChange B).unitsSMul fun _ => u).span_eq

/-- The `A`-span of `u ⊗ 1` in `B ⊗[L] L` is a free `A`-module, for a unit `u` of `B`. -/
instance free_span_unit_tmul_one (u : Bˣ) :
    Module.Free A (Submodule.span A {(u : B) ⊗ₜ[L] (1 : L)}) :=
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  have : Module.IsTorsionFree A (B ⊗[L] L) := .trans_faithfulSMul A B _
  inferInstance

variable (σ c A) in
/-- The unit isocrystal `L`, with Frobenius `σ`, zero monodromy and the lattice spanned by
`u ⊗ 1` in `B ⊗[L] L`, for a unit `u` of `B`. For `A = B_dR⁺`, `B = B_dR` and `u = tᵐ` this is
the lattice `tᵐ B_dR⁺` on the trivial rank-one module. -/
noncomputable abbrev trivialLine (u : Bˣ) : PhiNLatticeModule.{u} σ c A B :=
  of σ c L (σ : L →+* L).toSemilinearMap σ.bijective 0 (fun x => by simp)
    (Submodule.span A {(u : B) ⊗ₜ[L] (1 : L)})

@[simp]
theorem lattice_trivialLine (u : Bˣ) :
    (trivialLine σ c A u).lattice = Submodule.span A {(u : B) ⊗ₜ[L] (1 : L)} := (rfl)

/-- The lattices `A (u ⊗ 1)` and `A (u' ⊗ 1)` on the unit isocrystal agree exactly when `u'` is
`u` times a unit of `A`. -/
theorem lattice_trivialLine_eq_iff (u u' : Bˣ) :
    (trivialLine σ c A u).lattice = (trivialLine σ c A u').lattice ↔
      ∃ a : Aˣ, a • (u : B) = u' := by
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  -- Transport both spans along the `B`-linear isomorphism `B ⊗[L] L ≃ B`, `b ⊗ 1 ↦ b`.
  let e := (TensorProduct.AlgebraTensorModule.rid L B B).restrictScalars A
  have he (x : Bˣ) : Submodule.map e.toLinearMap (Submodule.span A {(x : B) ⊗ₜ[L] (1 : L)}) =
      Submodule.span A {(x : B)} := by
    simp [Submodule.map_span, e]
  rw [lattice_trivialLine, lattice_trivialLine,
    ← (Submodule.map_injective_of_injective e.injective).eq_iff, he, he,
    Submodule.span_singleton_eq_span_singleton]

/-- On the unit isocrystal, the lattices `A (tᵐ ⊗ 1)`, `m ∈ ℤ`, spanned by the powers of the image
`t` of a nonzero nonunit `ϖ` of `A`, are pairwise distinct. For `A = B_dR⁺` and a uniformizer `t`
these are the lattices `tᵐ B_dR⁺` on the trivial rank-one module. -/
theorem lattice_trivialLine_zpow_inj {ϖ : A} (hϖ : ϖ ≠ 0) (hu : ¬IsUnit ϖ) {m n : ℤ} :
    (trivialLine σ c A (Units.mk0 (algebraMap A B ϖ)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ) ^ m)).lattice =
      (trivialLine σ c A (Units.mk0 (algebraMap A B ϖ)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ) ^ n)).lattice ↔
      m = n := by
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨a, ha⟩ := (lattice_trivialLine_eq_iff _ _).mp h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at ha
  exact (Submodule.strictAnti_span_singleton_zpow hϖ hu).injective
    (Submodule.span_singleton_eq_span_singleton.mpr ⟨a, ha⟩)

end Unit

end PhiNLatticeModule

end TauCeti
