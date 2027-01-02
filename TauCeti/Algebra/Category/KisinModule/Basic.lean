/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Range
public import TauCeti.RingTheory.Polynomial.Distinguished
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.LinearAlgebra.Determinant.Injective

/-!
# Kisin modules of finite `E`-height

Let `S` be a commutative ring with an endomorphism `σ`, its Frobenius, and let `E ∈ S`. A
`σ`-semilinear endomorphism `φ` of an `S`-module `M` has **`E`-height at most `h`**
(`LinearMap.HasHeightLE`) when `E ^ h` kills the cokernel of its linearization
`1 ⊗ φ : S ⊗_{σ,S} M → M`, `s ⊗ m ↦ s • φ m`. The image of the linearization is the span
`φ(M)` of the image of `φ` (`ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm`), so the
condition reads `E ^ h • M ⊆ φ(M)`.

A **Kisin module** (`TauCeti.KisinModule σ E`) is a finite free `S`-module with a
`σ`-semilinear Frobenius of finite `E`-height. Its morphisms are the linear maps commuting with
the Frobenii. Kisin's case is the Breuil–Kisin ring `𝔖 = W(k)⟦u⟧` with the Frobenius `u ↦ u ^ p`
that is the Witt vector Frobenius on coefficients, and `E` an Eisenstein polynomial at `p`; the
Kisin modules of `E`-height at most `1` (`TauCeti.KisinModule.heightLE σ E 1`) form Kisin's
category `BT^φ_{/𝔖}`, which for `p > 2` classifies `p`-divisible groups over the ring of integers
of a `p`-adic field.

When `E` is a non-zero-divisor, the linearized Frobenius of a Kisin module is injective
(`TauCeti.KisinModule.linearization_injective`): it is a map between free modules of the same
finite rank whose cokernel is killed by a non-zero-divisor. A Kisin module of `E`-height `0` has
bijective linearization (`TauCeti.KisinModule.isIso_linearization_of_hasHeightLE_zero`), for any
`E`.

The rank-one module `S e` with `φ(e) = c • e` (`TauCeti.KisinModule.rankOne`) has `E`-height at most
`h` exactly when `c` divides `E ^ h`; for `c = 1` it is the unit object `(S, σ)`. Over a power
series ring `R⟦X⟧` and a polynomial `E` distinguished at a proper ideal `I` of `R`, the Frobenius
`x ↦ a • σ x` for `a ∈ I` has no finite `E`-height, and `x ↦ E • σ x` has `E`-height exactly `1`
when `E` has positive degree. Over `W(k)⟦u⟧` with `I = (p)`: the module `𝔖 e` with `φ(e) = p e`
is not a Kisin module, because `E(u) ≡ u ^ e` modulo `p` and no power of `E(u)` is divisible by
`p`.

## Main definitions

* `LinearMap.HasHeightLE φ E h`: `E ^ h • m` lies in the span of the image of `φ` for every `m`.
  Over a commutative ring this says that `E ^ h` kills the cokernel of the linearization of `φ`.
* `TauCeti.KisinModule σ E`: finite free `S`-modules with a `σ`-semilinear Frobenius of finite
  `E`-height, and their category.
* `TauCeti.KisinModule.linearization`: the linearized Frobenius `1 ⊗ φ : S ⊗_{σ,S} M → M`.
* `TauCeti.KisinModule.heightLE σ E h`: the full subcategory of Kisin modules of `E`-height at most
  `h`.
* `TauCeti.KisinModule.rankOne σ E c`: the rank-one module with `φ(e) = c • e`, and
  `TauCeti.KisinModule.unit σ E`, the case `c = 1`.

## Main results

* `TauCeti.KisinModule.range_linearization`: the image of the linearized Frobenius is the span of
  the image of the Frobenius.
* `TauCeti.KisinModule.linearization_injective`: for a non-zero-divisor `E`, the linearized
  Frobenius is injective.
* `TauCeti.KisinModule.isIso_linearization_of_hasHeightLE_zero`: in `E`-height `0`, the
  linearized Frobenius is an isomorphism.
* `LinearMap.hasHeightLE_smul_toSemilinearMap_iff`: `x ↦ c • σ x` has `E`-height at most `h`
  exactly when `c ∣ E ^ h`.
* `LinearMap.not_hasHeightLE_C_smul_toSemilinearMap`,
  `LinearMap.not_hasHeightLE_natCast_smul_toSemilinearMap`: over `R⟦X⟧` with `E` distinguished at
  `I ∋ a`, and over `W(k)⟦u⟧` with `a = p`, the Frobenius `x ↦ a • σ x` has no finite `E`-height.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.3 and §2.2.1.
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. 170 (2009),
  §1.1.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

/-! ### The `E`-height of a semilinear endomorphism -/

namespace LinearMap

section Semiring

variable {S M N : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [AddCommMonoid N]
  [Module S N] {σ : S →+* S}

/-- A `σ`-semilinear endomorphism `φ` of a module `M` over a semiring has `E`-height at most `h`
when `E ^ h • m ∈ span φ(M)` for every `m`. Over a commutative ring `S`, the span is the image of
the linearization `S ⊗_{σ,S} M → M`, `s ⊗ m ↦ s • φ m`, so the condition says that `E ^ h` kills the
cokernel of the linearization. -/
def HasHeightLE (φ : M →ₛₗ[σ] M) (E : S) (h : ℕ) : Prop :=
  ∀ m : M, E ^ h • m ∈ Submodule.span S (Set.range φ)

theorem hasHeightLE_iff {φ : M →ₛₗ[σ] M} {E : S} {h : ℕ} :
    φ.HasHeightLE E h ↔ ∀ m : M, E ^ h • m ∈ Submodule.span S (Set.range φ) :=
  Iff.rfl

/-- `E`-height at most `h` implies `E`-height at most `h'` for `h ≤ h'`. -/
theorem HasHeightLE.mono {φ : M →ₛₗ[σ] M} {E : S} {h h' : ℕ} (hφ : φ.HasHeightLE E h)
    (hh : h ≤ h') : φ.HasHeightLE E h' := fun m ↦ by
  rw [← pow_sub_mul_pow E hh, mul_smul]
  exact Submodule.smul_mem _ _ (hφ m)

/-- `E`-height `0` means that the image of `φ` spans `M`: the linearization is surjective. -/
theorem hasHeightLE_zero_iff {φ : M →ₛₗ[σ] M} {E : S} :
    φ.HasHeightLE E 0 ↔ Submodule.span S (Set.range φ) = ⊤ := by
  simp [hasHeightLE_iff, Submodule.eq_top_iff']

/-- The `E`-height bound passes to the target of a surjective linear map intertwining two
semilinear endomorphisms. -/
theorem HasHeightLE.of_surjective {φ : M →ₛₗ[σ] M} {ψ : N →ₛₗ[σ] N} {E : S} {h : ℕ}
    (hφ : φ.HasHeightLE E h) (f : M →ₗ[S] N) (hf : Function.Surjective f)
    (hfφ : ∀ m, f (φ m) = ψ (f m)) : ψ.HasHeightLE E h := by
  have hle : (Submodule.span S (Set.range φ)).map f ≤ Submodule.span S (Set.range ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨f m, (hfφ m).symm⟩
  intro n
  obtain ⟨m, rfl⟩ := hf n
  rw [← map_smul]
  exact hle (Submodule.mem_map_of_mem (hφ m))

end Semiring

section RankOne

variable {S : Type*} [CommSemiring S] (σ : S →+* S)

/-- The image of `x ↦ c • σ x` spans the ideal `(c)`. -/
theorem span_range_smul_toSemilinearMap (c : S) :
    Submodule.span S (Set.range (c • σ.toSemilinearMap)) = Submodule.span S {c} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨σ x, by simp [smul_eq_mul, mul_comm]⟩
  · rintro _ rfl
    exact Submodule.subset_span ⟨1, by simp⟩

/-- The Frobenius `x ↦ c • σ x` of the rank-one module `S` has `E`-height at most `h` exactly
when `c` divides `E ^ h`. -/
theorem hasHeightLE_smul_toSemilinearMap_iff {c E : S} {h : ℕ} :
    (c • σ.toSemilinearMap).HasHeightLE E h ↔ c ∣ E ^ h := by
  simp only [hasHeightLE_iff, span_range_smul_toSemilinearMap, Submodule.mem_span_singleton,
    smul_eq_mul]
  refine ⟨fun H ↦ ?_, fun ⟨a, ha⟩ m ↦ ⟨m * a, by rw [ha]; ring⟩⟩
  obtain ⟨a, ha⟩ := H 1
  exact ⟨a, by rw [← mul_one (E ^ h), ← ha]; ring⟩

end RankOne

section PowerSeries

open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} {E : R[X]}

/-- Over `R⟦X⟧`, for a polynomial `E` distinguished at a proper ideal `I` and `a ∈ I`, the
Frobenius `x ↦ a • σ x` of the rank-one module has no finite `E`-height, whatever the
endomorphism `σ`: modulo `I` no power of `E` is divisible by `a`. -/
theorem not_hasHeightLE_C_smul_toSemilinearMap (hE : E.IsDistinguishedAt I) (hI : I ≠ ⊤)
    {a : R} (ha : a ∈ I) (σ : PowerSeries R →+* PowerSeries R) (h : ℕ) :
    ¬ (PowerSeries.C a • σ.toSemilinearMap).HasHeightLE (E : PowerSeries R) h := by
  rw [hasHeightLE_smul_toSemilinearMap_iff]
  exact hE.not_C_dvd_coe_pow hI ha h

/-- Over `R⟦X⟧`, for a polynomial `E` of positive degree distinguished at a proper ideal, the
Frobenius `x ↦ E • σ x` of the rank-one module has `E`-height at most `h` exactly when `h ≠ 0`:
its `E`-height is exactly `1`. -/
theorem hasHeightLE_coe_smul_toSemilinearMap_iff (hE : E.IsDistinguishedAt I) (hI : I ≠ ⊤)
    (hd : 0 < E.natDegree) (σ : PowerSeries R →+* PowerSeries R) {h : ℕ} :
    ((E : PowerSeries R) • σ.toSemilinearMap).HasHeightLE (E : PowerSeries R) h ↔ h ≠ 0 := by
  rw [hasHeightLE_smul_toSemilinearMap_iff]
  refine ⟨?_, fun hh ↦ dvd_pow_self _ hh⟩
  rintro hdvd rfl
  exact hE.not_isUnit_coe hI hd (isUnit_of_dvd_one (pow_zero (E : PowerSeries R) ▸ hdvd))

/-- Over the Breuil–Kisin ring `W(k)⟦u⟧`, for `E` distinguished at `(p)` (for instance a monic
Eisenstein polynomial), the Frobenius `x ↦ p • σ x` of the rank-one module has no finite
`E`-height: its cokernel `W(k)⟦u⟧ ⧸ (p)` is killed by no power of `E ≡ u ^ e`. -/
theorem not_hasHeightLE_natCast_smul_toSemilinearMap {p : ℕ} [hp : Fact p.Prime] {k : Type*}
    [CommRing k] [CharP k p] {E : (WittVector p k)[X]}
    (hE : E.IsDistinguishedAt (Ideal.span {(p : WittVector p k)}))
    (σ : PowerSeries (WittVector p k) →+* PowerSeries (WittVector p k)) (h : ℕ) :
    ¬ ((p : PowerSeries (WittVector p k)) • σ.toSemilinearMap).HasHeightLE
      (E : PowerSeries (WittVector p k)) h := by
  rw [← map_natCast PowerSeries.C p]
  refine not_hasHeightLE_C_smul_toSemilinearMap hE ?_ (Ideal.mem_span_singleton_self _) σ h
  rw [Ne, Ideal.span_singleton_eq_top, WittVector.isUnit_natCast_iff]
  exact not_not.mpr dvd_rfl

end PowerSeries

end LinearMap

namespace TauCeti

variable {S : Type u} [CommRing S] (σ : S →+* S) (E : S)

/-- A **Kisin module** of finite `E`-height over a commutative ring `S` with Frobenius `σ`: a
finite free `S`-module with a `σ`-semilinear Frobenius `φ` such that some power of `E` kills the
cokernel of the linearization `1 ⊗ φ : S ⊗_{σ,S} M → M`. -/
structure KisinModule where
  /-- The underlying `S`-module. -/
  toModuleCat : ModuleCat.{u} S
  /-- The underlying module is free. -/
  [free : Module.Free S toModuleCat]
  /-- The underlying module is finitely generated. -/
  [finite : Module.Finite S toModuleCat]
  /-- The Frobenius, a `σ`-semilinear endomorphism. -/
  frobenius : toModuleCat →ₛₗ[σ] toModuleCat
  /-- The Frobenius has finite `E`-height. -/
  exists_hasHeightLE : ∃ h, frobenius.HasHeightLE E h

namespace KisinModule

variable {σ E}

instance : CoeSort (KisinModule σ E) (Type u) := ⟨fun M ↦ M.toModuleCat⟩

attribute [instance] free finite

/-- Bundle a finite free module with a semilinear Frobenius of finite `E`-height. -/
abbrev of (M : Type u) [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M]
    (φ : M →ₛₗ[σ] M) (hφ : ∃ h, φ.HasHeightLE E h) : KisinModule σ E where
  toModuleCat := ModuleCat.of S M
  frobenius := φ
  exists_hasHeightLE := hφ

/-! ### The linearized Frobenius -/

/-- The linearized Frobenius `1 ⊗ φ : S ⊗_{σ,S} M → M`, `s ⊗ m ↦ s • φ m`. -/
def linearization (M : KisinModule σ E) :
    (ModuleCat.extendScalars σ).obj M.toModuleCat ⟶ M.toModuleCat :=
  (ModuleCat.extendScalarsHomEquivSemilinearMap σ _ _).symm M.frobenius

@[simp]
theorem linearization_tmul (M : KisinModule σ E) (s : S) (m : M) :
    M.linearization.hom (s ⊗ₜ m) = s • M.frobenius m := by
  -- Here `s ⊗ₜ m` uses the module `S` over itself, while the lemma uses its restriction of scalars
  -- along `σ`: the two module structures agree by definition but not syntactically.
  exact ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul σ M.frobenius s m

/-- The image of the linearized Frobenius is the span of the image of the Frobenius. -/
theorem range_linearization (M : KisinModule σ E) :
    LinearMap.range M.linearization.hom = Submodule.span S (Set.range M.frobenius) :=
  ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm σ M.frobenius

/-- The Frobenius has `E`-height at most `h` exactly when `E ^ h` maps `M` into the image of the
linearized Frobenius, that is, kills its cokernel. -/
theorem hasHeightLE_iff_smul_mem_range_linearization (M : KisinModule σ E) {h : ℕ} :
    M.frobenius.HasHeightLE E h ↔ ∀ m : M, E ^ h • m ∈ LinearMap.range M.linearization.hom := by
  rw [range_linearization, LinearMap.hasHeightLE_iff]

/-- The linearized Frobenius of a Kisin module whose cokernel is killed by a non-zero-divisor
`E ^ h` is injective: it is a map between free modules of the same finite rank. -/
theorem linearization_injective_of_hasHeightLE (M : KisinModule σ E) {h : ℕ}
    (hE : E ^ h ∈ nonZeroDivisors S) (hM : M.frobenius.HasHeightLE E h) :
    Function.Injective M.linearization.hom := by
  let b := Module.Free.chooseBasis S M
  -- Identify the source `S ⊗_{σ,S} M` with `M` through the bases `1 ⊗ bᵢ` and `bᵢ`.
  let e := (ModuleCat.ExtendScalars.basis σ b).equiv b (Equiv.refl _)
  have hinj := LinearMap.injective_of_smul_mem_range
    (f := M.linearization.hom ∘ₗ e.symm.toLinearMap) hE fun m ↦ by
      rw [LinearMap.range_comp_of_range_eq_top _ e.symm.range]
      exact M.hasHeightLE_iff_smul_mem_range_linearization.mp hM m
  intro x y hxy
  exact e.injective (hinj (by simpa using hxy))

/-- When `E` is a non-zero-divisor, the linearized Frobenius of a Kisin module is injective. -/
theorem linearization_injective (M : KisinModule σ E) (hE : E ∈ nonZeroDivisors S) :
    Function.Injective M.linearization.hom :=
  have ⟨_, hM⟩ := M.exists_hasHeightLE
  M.linearization_injective_of_hasHeightLE (pow_mem hE _) hM

/-- In `E`-height `0`, the linearized Frobenius is an isomorphism, for any `E`. -/
theorem isIso_linearization_of_hasHeightLE_zero (M : KisinModule σ E)
    (hM : M.frobenius.HasHeightLE E 0) : IsIso M.linearization := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨M.linearization_injective_of_hasHeightLE (by simp [one_mem]) hM, ?_⟩
  rw [← LinearMap.range_eq_top, range_linearization, ← LinearMap.hasHeightLE_zero_iff]
  exact hM

/-! ### Morphisms -/

/-- A morphism of Kisin modules: a linear map commuting with the Frobenii. -/
@[ext]
structure Hom (M N : KisinModule σ E) where
  /-- The underlying linear map. -/
  hom : M →ₗ[S] N
  /-- The linear map commutes with the Frobenii. -/
  hom_frobenius : ∀ x, hom (M.frobenius x) = N.frobenius (hom x)

attribute [simp] Hom.hom_frobenius

instance {M N : KisinModule σ E} : FunLike (Hom M N) M N where
  coe f := f.hom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

instance : Category (KisinModule σ E) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun x ↦ by simp⟩

instance : ConcreteCategory (KisinModule σ E) Hom where
  hom f := f
  ofHom f := f

variable {M N P : KisinModule σ E}

@[simp]
theorem Hom.coe_hom_apply (f : M ⟶ N) (x : M) : f x = f.hom x := (rfl)

/-- Bundle a linear map commuting with the Frobenii as a morphism of Kisin modules. -/
abbrev ofHom (f : M →ₗ[S] N) (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x)) : M ⟶ N :=
  ⟨f, hf⟩

@[simp]
theorem ofHom_hom (f : M ⟶ N) : ofHom f.hom f.hom_frobenius = f := (rfl)

@[simp]
theorem hom_ofHom (f : M →ₗ[S] N) (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x)) :
    (ofHom f hf).hom = f := (rfl)

/-- Morphisms of Kisin modules are determined by their underlying linear maps. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp]
theorem hom_id (M : KisinModule σ E) : (𝟙 M : M ⟶ M).hom = LinearMap.id := (rfl)

@[simp]
theorem hom_comp (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- The forgetful functor to `S`-modules. -/
instance : HasForget₂ (KisinModule σ E) (ModuleCat.{u} S) where
  forget₂ :=
    { obj M := M.toModuleCat
      map f := ModuleCat.ofHom f.hom }

@[simp]
theorem forget₂_obj (M : KisinModule σ E) :
    (forget₂ (KisinModule σ E) (ModuleCat S)).obj M = M.toModuleCat := (rfl)

@[simp]
theorem forget₂_map (f : M ⟶ N) :
    ((forget₂ (KisinModule σ E) (ModuleCat S)).map f).hom = f.hom := (rfl)

instance : (forget₂ (KisinModule σ E) (ModuleCat.{u} S)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- A linear equivalence commuting with the Frobenii is an isomorphism of Kisin modules. -/
def isoMk (e : M ≃ₗ[S] N) (he : ∀ x, e (M.frobenius x) = N.frobenius (e x)) : M ≅ N where
  hom := ofHom e.toLinearMap he
  inv := ofHom e.symm.toLinearMap fun y ↦ e.injective (by simp [he])
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

@[simp]
theorem isoMk_hom_hom (e : M ≃ₗ[S] N) (he : ∀ x, e (M.frobenius x) = N.frobenius (e x)) :
    (isoMk e he).hom.hom = e.toLinearMap := (rfl)

@[simp]
theorem isoMk_inv_hom (e : M ≃ₗ[S] N) (he : ∀ x, e (M.frobenius x) = N.frobenius (e x)) :
    (isoMk e he).inv.hom = e.symm.toLinearMap := (rfl)

/-- A morphism of Kisin modules is an isomorphism exactly when its underlying linear map is
bijective: the inverse linear map automatically commutes with the Frobenii. -/
theorem isIso_iff_bijective (f : M ⟶ N) : IsIso f ↔ Function.Bijective f.hom := by
  refine ⟨fun _ ↦ ConcreteCategory.bijective_of_isIso f, fun hf ↦ ?_⟩
  exact (isoMk (LinearEquiv.ofBijective f.hom hf) f.hom_frobenius).isIso_hom

/-! ### Kisin modules of bounded `E`-height -/

variable (σ E) in
/-- The full subcategory of Kisin modules of `E`-height at most `h`. For `h = 1` over the
Breuil–Kisin ring this is Kisin's category `BT^φ_{/𝔖}`. -/
def heightLE (h : ℕ) : ObjectProperty (KisinModule σ E) :=
  fun M ↦ M.frobenius.HasHeightLE E h

@[simp]
theorem heightLE_iff {h : ℕ} : heightLE σ E h M ↔ M.frobenius.HasHeightLE E h := Iff.rfl

/-- The `E`-height bound passes to the target of a morphism that is surjective. -/
theorem hasHeightLE_of_surjective {h : ℕ} (f : M ⟶ N) (hf : Function.Surjective f.hom)
    (hM : M.frobenius.HasHeightLE E h) : N.frobenius.HasHeightLE E h :=
  hM.of_surjective f.hom hf f.hom_frobenius

instance (h : ℕ) : (heightLE σ E h).IsClosedUnderIsomorphisms where
  of_iso e hM := hasHeightLE_of_surjective e.hom
    ((ConcreteCategory.bijective_of_isIso e.hom).surjective) hM

/-! ### Rank-one Kisin modules -/

variable (σ E) in
/-- The rank-one Kisin module `S e` with Frobenius `φ(e) = c • e`, that is `x ↦ c • σ x` on `S`,
for `c` dividing a power of `E`. -/
-- Exposed so that the carrier of the rank-one module is `S` in the statements below.
@[expose] def rankOne (c : S) (hc : ∃ h, c ∣ E ^ h) : KisinModule σ E :=
  of S (c • σ.toSemilinearMap) <| by
    simpa only [LinearMap.hasHeightLE_smul_toSemilinearMap_iff] using hc

@[simp]
theorem rankOne_frobenius_apply (c : S) (hc : ∃ h, c ∣ E ^ h) (x : S) :
    (rankOne σ E c hc).frobenius x = c * σ x := (rfl)

/-- The Frobenius of a rank-one Kisin module as a semilinear map on `S`. -/
theorem rankOne_frobenius (c : S) (hc : ∃ h, c ∣ E ^ h) :
    @Eq (S →ₛₗ[σ] S) (rankOne σ E c hc).frobenius (c • σ.toSemilinearMap) :=
  LinearMap.ext (rankOne_frobenius_apply c hc)

/-- The rank-one Kisin module with Frobenius `x ↦ c • σ x` has `E`-height at most `h` exactly when
`c` divides `E ^ h`. -/
@[simp]
theorem hasHeightLE_rankOne_frobenius_iff (c : S) (hc : ∃ h, c ∣ E ^ h) {h : ℕ} :
    (rankOne σ E c hc).frobenius.HasHeightLE E h ↔ c ∣ E ^ h :=
  LinearMap.hasHeightLE_smul_toSemilinearMap_iff σ

variable (σ E) in
/-- The unit Kisin module `(S, σ)`. -/
-- Exposed so that the carrier of the unit is `S` in the statements below.
@[expose] def unit : KisinModule σ E :=
  rankOne σ E 1 ⟨0, one_dvd _⟩

@[simp]
theorem unit_frobenius_apply (x : S) : (unit σ E).frobenius x = σ x :=
  (rankOne_frobenius_apply 1 _ x).trans (one_mul (σ x))

/-- The Frobenius of the unit Kisin module as a semilinear map on `S`. -/
theorem unit_frobenius :
    @Eq (S →ₛₗ[σ] S) (unit σ E).frobenius σ.toSemilinearMap :=
  LinearMap.ext fun s : S ↦ unit_frobenius_apply s

/-- The unit Kisin module has `E`-height at most `h` for every `h`, in particular `E`-height `0`. -/
theorem hasHeightLE_unit_frobenius (h : ℕ) : (unit σ E).frobenius.HasHeightLE E h :=
  (hasHeightLE_rankOne_frobenius_iff 1 _).mpr (one_dvd _)

end KisinModule

end TauCeti
