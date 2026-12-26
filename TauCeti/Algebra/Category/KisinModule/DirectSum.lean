/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Duality
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Finite direct sums of Kisin modules

Let `S` be a commutative ring with an endomorphism `σ` and let `E ∈ S`. The category of Kisin
modules is preadditive, and a finite family `(Mᵢ)` has the direct sum `∏ᵢ Mᵢ` with the componentwise
Frobenius (`TauCeti.KisinModule.pi`). It has `E`-height at most `h` exactly when every `Mᵢ` has
(`TauCeti.KisinModule.hasHeightLE_pi_frobenius_iff`). So the category of Kisin modules, and for each
`h` the full subcategory of those of `E`-height at most `h`, have finite biproducts.

The twisted duality functor is additive, and the twisted dual of a direct sum is the direct sum of
the twisted duals (`TauCeti.KisinModule.twistedDualPiIso`). In particular, for `cᵢ * dᵢ = E ^ h`, the
twisted dual of the free module with Frobenius matrix `diag(cᵢ)` is the one with Frobenius matrix
`diag(dᵢ)` (`TauCeti.KisinModule.twistedDualPiRankOneIso`). For `h = 1`, duality exchanges
`diag(1, E)` and `diag(E, 1)`.

## References

* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525v4, §4.1.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.3.
-/

public section

noncomputable section

open CategoryTheory Limits Module Opposite
open scoped nonZeroDivisors

universe u

/-! ### Products of semilinear endomorphisms -/

namespace LinearMap

variable {S ι : Type*} [CommRing S] {σ : S →+* S} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module S (M i)] {φ : ∀ i, M i →ₛₗ[σ] M i} {E : S} {h : ℕ}

/-- A finite product of semilinear endomorphisms has `E`-height at most `h` exactly when every
factor has. -/
theorem hasHeightLE_pi_iff [Finite ι] {Φ : (∀ i, M i) →ₛₗ[σ] ∀ i, M i}
    (hΦ : ∀ x i, Φ x i = φ i (x i)) : Φ.HasHeightLE E h ↔ ∀ i, (φ i).HasHeightLE E h := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun H i ↦ H.of_surjective (LinearMap.proj i) (LinearMap.proj_surjective i)
    fun x ↦ hΦ x i, fun H ↦ hasHeightLE_iff.mpr fun x ↦ ?_⟩
  rw [← LinearMap.sum_single_apply M (E ^ h • x)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hle : (Submodule.span S (Set.range (φ i))).map (LinearMap.single S M i) ≤
      Submodule.span S (Set.range Φ) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Pi.single i m, funext fun j ↦ ?_⟩
    rw [hΦ]
    exact Pi.apply_single (fun j ↦ φ j) (fun j ↦ map_zero _) i m j
  exact hle (Submodule.mem_map_of_mem (hasHeightLE_iff.mp (H i) (x i)))

end LinearMap

namespace TauCeti.KisinModule

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S} {h : ℕ}

/-! ### The preadditive structure -/

section Preadditive

variable {M N : KisinModule σ E}

instance : Zero (M ⟶ N) := ⟨ofHom 0 fun _ ↦ by simp⟩

instance : Add (M ⟶ N) := ⟨fun f g ↦ ofHom (f.hom + g.hom) fun _ ↦ by simp⟩

instance : Neg (M ⟶ N) := ⟨fun f ↦ ofHom (-f.hom) fun _ ↦ by simp⟩

instance : Sub (M ⟶ N) := ⟨fun f g ↦ ofHom (f.hom - g.hom) fun _ ↦ by simp⟩

instance : SMul ℕ (M ⟶ N) := ⟨fun n f ↦ ofHom (n • f.hom) fun _ ↦ by simp⟩

instance : SMul ℤ (M ⟶ N) := ⟨fun n f ↦ ofHom (n • f.hom) fun _ ↦ by simp⟩

@[simp]
theorem hom_zero : (0 : M ⟶ N).hom = 0 := (rfl)

@[simp]
theorem hom_add (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := (rfl)

@[simp]
theorem hom_neg (f : M ⟶ N) : (-f).hom = -f.hom := (rfl)

@[simp]
theorem hom_sub (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := (rfl)

instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f : M ⟶ N ↦ f.hom) (fun _ _ ↦ hom_ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : Preadditive (KisinModule σ E) where
  add_comp _ _ _ f f' g := hom_ext (LinearMap.comp_add f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := hom_ext (LinearMap.add_comp f.hom g'.hom g.hom)

@[simp]
theorem hom_sum {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (AddMonoidHom.mk' (fun f : M ⟶ N ↦ f.hom) hom_add) f s

instance : (forget₂ (KisinModule σ E) (ModuleCat.{u} S)).Additive where
  map_add := rfl

end Preadditive

/-! ### Finite direct sums -/

section Pi

variable {ι : Type} [Finite ι]

/-- The direct sum of a finite family of Kisin modules, with the componentwise Frobenius. -/
-- Exposed so that the carrier is `∀ i, M i` in the statements below.
@[expose] def pi (M : ι → KisinModule σ E) : KisinModule σ E :=
  of (∀ i, M i)
    { toFun x i := (M i).frobenius (x i)
      map_add' x y := funext fun i ↦ map_add _ (x i) (y i)
      map_smul' c x := funext fun i ↦ map_smulₛₗ _ c (x i) } <| by
    have := Fintype.ofFinite ι
    choose h hM using fun i ↦ (M i).exists_hasHeightLE
    exact ⟨Finset.univ.sup h, (LinearMap.hasHeightLE_pi_iff fun _ _ ↦ rfl).mpr fun i ↦
      (hM i).mono (Finset.le_sup (Finset.mem_univ i))⟩

@[simp]
theorem pi_frobenius_apply (M : ι → KisinModule σ E) (x : ∀ i, M i) (i : ι) :
    (pi M).frobenius x i = (M i).frobenius (x i) := (rfl)

/-- A finite direct sum of Kisin modules has `E`-height at most `h` exactly when every summand
has. -/
@[simp]
theorem hasHeightLE_pi_frobenius_iff (M : ι → KisinModule σ E) :
    (pi M).frobenius.HasHeightLE E h ↔ ∀ i, (M i).frobenius.HasHeightLE E h :=
  LinearMap.hasHeightLE_pi_iff (pi_frobenius_apply M)

/-- The inclusion of a summand commutes with the componentwise Frobenius. -/
theorem single_frobenius [DecidableEq ι] (M : ι → KisinModule σ E) (i : ι) (m : M i) :
    LinearMap.single S (fun i ↦ M i) i ((M i).frobenius m) =
      (pi M).frobenius (LinearMap.single S (fun i ↦ M i) i m) :=
  funext fun j ↦ (Pi.apply_single (fun j ↦ (M j).frobenius) (fun _ ↦ map_zero _) i m j).symm

open scoped Classical in
/-- The direct sum `TauCeti.KisinModule.pi M` with its projections and inclusions. -/
@[expose, simps] def piBicone (M : ι → KisinModule σ E) : Bicone M where
  pt := pi M
  π i := ofHom (M := pi M) (LinearMap.proj i) fun _ ↦ rfl
  ι i := ofHom (N := pi M) (LinearMap.single S (fun i ↦ M i) i) (single_frobenius M i)
  ι_π i j := by
    refine hom_ext (LinearMap.ext fun m ↦ ?_)
    split_ifs with hij
    · subst hij
      exact Pi.single_eq_same (M := fun i ↦ M i) i m
    · exact Pi.single_eq_of_ne' (M := fun i ↦ M i) hij m

/-- The direct sum `TauCeti.KisinModule.pi M` is the biproduct of the family `M`. -/
def piBiconeIsBilimit (M : ι → KisinModule σ E) : (piBicone M).IsBilimit :=
  letI := Fintype.ofFinite ι
  isBilimitOfTotal _ <| hom_ext <| LinearMap.ext fun x ↦ by
    classical
    rw [hom_sum, LinearMap.sum_apply]
    exact LinearMap.sum_single_apply (fun i ↦ M i) x

instance : HasFiniteBiproducts (KisinModule σ E) where
  out _ := { has_biproduct M := ⟨⟨⟨piBicone M, piBiconeIsBilimit M⟩⟩⟩ }

instance : (heightLE σ E h).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        let M (j : J) := p.diag.obj ⟨j⟩
        have e : pi M ≅ X := (piBiconeIsBilimit M).isLimit.conePointsIsoOfNatIso p.isLimit
          (Discrete.natIso fun _ ↦ Iso.refl _)
        exact (heightLE σ E h).prop_of_iso e <| heightLE_iff.mpr <|
          (hasHeightLE_pi_frobenius_iff M).mpr fun j ↦ heightLE_iff.mp (p.prop_diag_obj ⟨j⟩) }

instance : HasFiniteBiproducts (heightLE σ E h).FullSubcategory :=
  .of_hasFiniteProducts

end Pi

/-! ### Duality and direct sums -/

section Duality

instance (hE : E ∈ S⁰) : (twistedDualFunctor σ h hE).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ <| hom_ext <|
    LinearMap.ext fun u : Dual S _ ↦ LinearMap.ext fun m ↦
      map_add u (f.unop.hom.hom m) (g.unop.hom.hom m)

variable {ι : Type} [Finite ι]

/-- The direct sum of a finite family of Kisin modules of `E`-height at most `h`. -/
@[expose, simps] def piOfHeightLE (M : ι → (heightLE σ E h).FullSubcategory) :
    (heightLE σ E h).FullSubcategory where
  obj := pi fun i ↦ (M i).obj
  property := heightLE_iff.mpr <|
    (hasHeightLE_pi_frobenius_iff _).mpr fun i ↦ heightLE_iff.mp (M i).property

open scoped Classical in
/-- The twisted dual of a finite direct sum is the direct sum of the twisted duals, by restriction
of linear forms to the summands. -/
def twistedDualPiIso (hE : E ∈ S⁰) (M : ι → (heightLE σ E h).FullSubcategory) :
    twistedDual hE (piOfHeightLE M) ≅ piOfHeightLE fun i ↦ twistedDual hE (M i) :=
  letI := Fintype.ofFinite ι
  ObjectProperty.isoMk _ <| isoMk (N := pi fun i ↦ (twistedDual hE (M i)).obj)
    (LinearMap.lsum S (fun i ↦ (M i).obj) S).symm fun f ↦ funext fun i ↦
      (heightLE_iff.mp (M i).property).dualMap_twistedDual
        (heightLE_iff.mp (piOfHeightLE M).property) hE (LinearMap.single S (fun i ↦ (M i).obj) i)
        (single_frobenius (fun i ↦ (M i).obj) i) f

/-- The free module `S^ι` with Frobenius matrix `diag(cᵢ)`: `x ↦ (cᵢ * σ xᵢ)`. -/
@[simp]
theorem piOfHeightLE_rankOneOfDvd_frobenius_apply {c : ι → S} (hc : ∀ i, c i ∣ E ^ h) (x : ι → S)
    (i : ι) :
    (piOfHeightLE fun i ↦ rankOneOfDvd σ (hc i)).obj.frobenius x i = c i * σ (x i) := (rfl)

/-- For `cᵢ * dᵢ = E ^ h`, the twisted dual of the free module with Frobenius matrix `diag(cᵢ)` is
the free module with Frobenius matrix `diag(dᵢ)`. -/
def twistedDualPiRankOneIso (hE : E ∈ S⁰) {c d : ι → S} (hcd : ∀ i, c i * d i = E ^ h) :
    twistedDual hE (piOfHeightLE fun i ↦ rankOneOfDvd σ (Dvd.intro (d i) (hcd i))) ≅
      piOfHeightLE fun i ↦ rankOneOfDvd σ (Dvd.intro_left (c i) (hcd i)) :=
  twistedDualPiIso hE _ ≪≫ ObjectProperty.isoMk _
    (isoMk (N := pi fun i ↦ (rankOneOfDvd σ (Dvd.intro_left (c i) (hcd i))).obj)
      (LinearEquiv.piCongrRight fun _ ↦ LinearMap.ringLmapEquivSelf S S S) fun f ↦ funext fun i ↦
        LinearMap.HasHeightLE.twistedDual_smul_toSemilinearMap_apply_one
          ((LinearMap.hasHeightLE_smul_toSemilinearMap_iff σ).mpr (Dvd.intro (d i) (hcd i))) hE
          (hcd i) (f i))

end Duality

end TauCeti.KisinModule
