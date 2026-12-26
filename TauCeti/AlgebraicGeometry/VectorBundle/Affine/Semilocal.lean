/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.Algebra.Module.Projective.Semilocal
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pullback

/-!
# Vector bundles on semilocal affine schemes are free

A finitely generated flat module over a semilocal ring which has the same rank `n` at every
maximal ideal is free of rank `n` (Mathlib's `Module.free_of_flat_of_finrank_eq`, Stacks 02M9).
Through the equivalence `FiniteLocallyFreeSheaf.finiteProjectiveEquiv` between finitely generated
projective modules and finite locally free sheaves on an affine scheme, a finite locally free sheaf
of constant rank `n` on an affine scheme whose ring of global functions has finitely many maximal
ideals is the free sheaf on `n` generators.

This applies to every scheme finite over a field `k`: its ring of global functions is a
finite-dimensional `k`-algebra, hence Artinian, hence semilocal. So on such a scheme, for instance
on the closed subscheme cut out by an effective Cartier divisor on a curve, every vector bundle of
constant rank is trivial. For schemes finite over a field this is the higher-rank analogue of the
triviality of line bundles on discrete schemes
(`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_discreteTopology`).

More generally, for a finite morphism `f : X ⟶ Y` and a point `y` of `Y`, a vector bundle on `X`
with the same rank at all points over `y` is trivial over `f ⁻¹ W` for small enough neighbourhoods
`W` of `y`: the base change of `X` to
the local ring of `Y` at `y` is semilocal, and a basis over it extends to a neighbourhood.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum`:
  over a semilocal ring `R`, a finite locally free sheaf of constant rank `n` on `Spec R` is free on
  `n` generators;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isAffine`: the
  same on an affine scheme with semilocal ring of global functions;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite`: on a
  scheme finite over a field, every vector bundle of constant rank `r` is `𝒪^r`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_mem_nonempty_pullback_iso_free`: for a
  finite morphism `f : X ⟶ Y`, a vector bundle on `X` with the same rank at all points over `y` is
  trivial on the preimage of a neighbourhood of `y`, with the variant
  `FiniteLocallyFreeSheaf.FixedRank.exists_mem_nonempty_pullback_iso_free` for constant rank;
* `AlgebraicGeometry.Scheme.Hom.tensorPushforwardIsoBiproduct`: for a morphism `f : Z ⟶ X` from
  such an affine scheme `Z` and a vector bundle `E` of constant rank `r` on `X`,
  `E ⊗ f_* G ≅ (f_* G)^{⊕r}` for every sheaf of modules `G` on `Z`, by the projection formula.

## References

* [The Stacks Project, Tag 02M9](https://stacks.math.columbia.edu/tag/02M9)
-/

public section

open CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

/-- **Vector bundles over a semilocal ring are free.** If `R` has finitely many maximal ideals,
a finite locally free sheaf `E` on `Spec R` of rank `n` at every point is isomorphic to the free
sheaf on `n` generators. -/
theorem nonempty_iso_free_of_finite_maximalSpectrum {R : CommRingCat.{u}}
    [Finite (MaximalSpectrum R)] (E : FiniteLocallyFreeSheaf (Spec R)) {n : ℕ}
    (hn : ∀ x, E.rank x = n) : Nonempty (E ≅ free (Spec R) (ULift.{u} (Fin n))) := by
  obtain ⟨_, _⟩ := finite_projective_moduleSpecΓ E
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq R (moduleSpecΓFunctor.obj E.obj) n
    fun P ↦ by
      let _ := Ideal.Quotient.field P.asIdeal
      -- The rank of `R ⧸ P ⊗ Γ E` over the field `R ⧸ P` is its rank at the zero ideal, which
      -- is the rank of `Γ E` at the preimage `P` of the zero ideal.
      have h := Module.rankAtStalk_baseChange (R := R) (S := R ⧸ P.asIdeal)
        (M := moduleSpecΓFunctor.obj E.obj) ⟨⊥, Ideal.isPrime_bot⟩
      have hP : PrimeSpectrum.comap (algebraMap R (R ⧸ P.asIdeal)) ⟨⊥, Ideal.isPrime_bot⟩ =
          ⟨P.asIdeal, P.isMaximal.isPrime⟩ :=
        PrimeSpectrum.ext (by
          simp [Ideal.Quotient.algebraMap_eq, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker])
      rw [Module.rankAtStalk_eq_finrank_of_free, hP] at h
      exact h.trans ((rank_apply_eq_rankAtStalk E ⟨P.asIdeal, P.isMaximal.isPrime⟩).symm.trans
          (hn _))
  exact ⟨isoFreeOfBasis E (b.reindex Equiv.ulift.symm)⟩

/-- **Vector bundles are free locally on the base of a finite morphism.** Let `f : X ⟶ Y` be a
finite morphism, `y` a point of `Y` and `E` a finite locally free sheaf on `X` which has rank `n` at
every point over `y`. Then `y` has an open neighbourhood `W` such that `E` is isomorphic to the free
sheaf on `n` generators on `f ⁻¹ W`. -/
theorem exists_mem_nonempty_pullback_iso_free {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (E : FiniteLocallyFreeSheaf X) (y : Y) {n : ℕ} (hn : ∀ x, f x = y → E.rank x = n) :
    ∃ W : Y.Opens, y ∈ W ∧
      Nonempty ((pullback (f ⁻¹ᵁ W).ι).obj E ≅ free _ (ULift.{u} (Fin n))) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hV := hU.preimage f
  let A := Γ(Y, U)
  let S := Γ(X, f ⁻¹ᵁ U)
  let : Algebra A S := (f.app U).hom.toAlgebra
  have : Module.Finite A S := f.finite_app U hU
  let E' := (pullback hV.fromSpec).obj E
  obtain ⟨_, _⟩ := finite_projective_moduleSpecΓ E'
  -- A prime of `S` over the prime of `y` is a point of `X` over `y`.
  have hE' (q : PrimeSpectrum S) (hq : q.comap (algebraMap A S) = hU.primeIdealOf ⟨y, hy⟩) :
      Module.rankAtStalk (moduleSpecΓFunctor.obj E'.obj) q = n := by
    refine (rank_apply_eq_rankAtStalk E' q).symm.trans
      ((rank_pullback_apply hV.fromSpec E q).trans (hn _ ?_))
    have h := congrArg (fun g : Spec Γ(X, f ⁻¹ᵁ U) ⟶ Y ↦ g q)
      (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl)
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h.symm.trans ((congrArg hU.fromSpec hq).trans (hU.fromSpec_primeIdealOf ⟨y, hy⟩))
  obtain ⟨a, ha, ⟨b⟩⟩ := Module.exists_notMem_nonempty_basis_tensorProduct_away (A := A) (S := S)
    (moduleSpecΓFunctor.obj E'.obj) (hU.primeIdealOf ⟨y, hy⟩) hE'
  let φ : S ⟶ CommRingCat.of (Localization.Away (algebraMap A S a)) :=
    CommRingCat.ofHom (algebraMap _ _)
  let e : (pullback (Spec.map φ ≫ hV.fromSpec)).obj E ≅ free _ (ULift.{u} (Fin n)) :=
    ((pullbackComp _ _).app E).symm ≪≫
      pullbackSpecMapIsoFreeOfBasis _ E' (b.reindex Equiv.ulift.symm)
  -- The preimage of `D(a)` is the image of `Spec S_a`.
  refine ⟨Y.basicOpen a, (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hy⟩ a).mpr ha, ?_⟩
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : IsOpenImmersion (Spec.map φ) :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom _)))
  have hr : Set.range (f ⁻¹ᵁ Y.basicOpen a).ι ⊆ Set.range (Spec.map φ ≫ hV.fromSpec) := by
    rw [Scheme.Opens.range_ι, f.preimage_basicOpen, ← hV.fromSpec_image_basicOpen]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away
      (algebraMap A S a)) (algebraMap A S a)).ge hx
    exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩
  rw [← IsOpenImmersion.lift_fac (Spec.map φ ≫ hV.fromSpec) (f ⁻¹ᵁ Y.basicOpen a).ι hr]
  exact ⟨((pullbackComp _ _).app E).symm ≪≫ (pullback _).mapIso e ≪≫ pullbackFreeIso _ _⟩

namespace FixedRank

variable {X : Scheme.{u}} {r : ℕ}

/-- **Vector bundles on a semilocal affine scheme are free.** On an affine scheme `X` whose ring
of global functions has finitely many maximal ideals, every finite locally free sheaf of constant
rank `r` is isomorphic to the free sheaf `𝒪_X^r`. -/
theorem nonempty_iso_free_of_isAffine [IsAffine X] [Finite (MaximalSpectrum Γ(X, ⊤))]
    (E : FixedRank X r) : Nonempty (E ≅ free X r) := by
  let φ := X.isoSpec
  obtain ⟨e⟩ := nonempty_iso_free_of_finite_maximalSpectrum ((pullback φ.inv).obj E).obj
    (rank_apply _)
  -- Pulling the trivialisation on `Spec Γ(X, ⊤)` back along `X ≅ Spec Γ(X, ⊤)` trivialises `E`.
  have h := nonempty_pullback_comp_iso_free φ.hom φ.inv E
    ⟨ObjectProperty.isoMk _ (e ≪≫ eqToIso (free_obj _ r).symm)⟩
  rw [φ.hom_inv_id] at h
  exact h.map (((pullbackId X r).app E).symm ≪≫ ·)

/-- **Vector bundles on a scheme finite over a field are free.** If `X` is finite over a field
`k`, every finite locally free sheaf of constant rank `r` on `X` is isomorphic to `𝒪_X^r`: the
ring of global functions of `X` is a finite-dimensional `k`-algebra, hence semilocal. -/
theorem nonempty_iso_free_of_isFinite (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [IsFinite (X ↘ Spec (.of k))] (E : FixedRank X r) : Nonempty (E ≅ free X r) := by
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of k))
  let _ : Algebra k Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom.toAlgebra
  have : Module.Finite k Γ(X, ⊤) := (X ↘ Spec (.of k)).moduleFinite_appTop rfl
  have : IsArtinianRing Γ(X, ⊤) := .of_finite k Γ(X, ⊤)
  exact nonempty_iso_free_of_isAffine E

/-- **Vector bundles of constant rank are free locally on the base of a finite morphism.** Let
`f : X ⟶ Y` be a finite morphism and `E` a finite locally free sheaf of constant rank `r` on `X`.
Every point of `Y` has an open neighbourhood `W` such that `E` is isomorphic to the free sheaf of
rank `r` on `f ⁻¹ W`. -/
theorem exists_mem_nonempty_pullback_iso_free (f : X ⟶ Y) [IsFinite f] (E : FixedRank X r) (y : Y) :
    ∃ W : Y.Opens, y ∈ W ∧ Nonempty ((pullback (f ⁻¹ᵁ W).ι).obj E ≅ free _ r) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_mem_nonempty_pullback_iso_free f E.obj y
    fun x _ ↦ rank_apply E x
  exact ⟨W, hW, ⟨ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj _ E) ≪≫ e ≪≫ eqToIso (free_obj _ r).symm)⟩⟩

end FixedRank

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

variable {X Z : Scheme.{u}} (f : Z ⟶ X) [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))]

/-- **Twisting a direct image from a semilocal affine scheme by a vector bundle.** Let `Z` be an
affine scheme with finitely many closed points, `f : Z ⟶ X` a morphism and `E` a vector bundle of
constant rank `r` on `X`. For every sheaf of modules `G` on `Z`, `E ⊗ f_* G ≅ (f_* G)^{⊕r}`,
through the projection formula `E ⊗ f_* G ≅ f_* (f^* E ⊗ G)` and a chosen trivialization
`f^* E ≅ 𝒪_Z^r` of the pullback of `E` to the semilocal scheme `Z`; the isomorphism depends on that
choice. -/
noncomputable def tensorPushforwardIsoBiproduct {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (G : Z.Modules) :
    E.obj.obj ⊗ (pushforward f).obj G ≅ ⨁ fun _ : Fin r ↦ (pushforward f).obj G :=
  have : HasBiproduct (C := Z.Modules) fun _ : ULift.{u} (Fin r) ↦ G :=
    HasBiproduct.of_hasCoproduct _
  -- `f^* E ≅ 𝒪_Z^r`, so `f^* E ⊗ G ≅ G ⊗ 𝒪_Z^r ≅ G^{⊕r}`.
  let e := (FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isAffine
    ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E)).some
  let e₁ : ((FiniteLocallyFreeSheaf.pullback f).obj E.obj).obj ≅
      SheafOfModules.free (R := Z.ringCatSheaf) (ULift.{u} (Fin r)) :=
    eqToIso (congrArg (·.obj) (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f E).symm) ≪≫
      (isFiniteLocallyFree Z).ι.mapIso
        ((FiniteLocallyFreeSheaf.isConstantRank Z r).ι.mapIso e) ≪≫
      eqToIso (by
        rw [ObjectProperty.ι_obj, ObjectProperty.ι_obj, FiniteLocallyFreeSheaf.FixedRank.free_obj,
          FiniteLocallyFreeSheaf.free_obj])
  let e₂ : ((FiniteLocallyFreeSheaf.pullback f).obj E.obj).obj ⊗ G ≅
      ⨁ fun _ : Fin r ↦ G :=
    whiskerRightIso e₁ G ≪≫ β_ _ G ≪≫
      -- `Z.ringCatSheaf` and `TauCeti.SheafOfModules.ringCatSheaf Z.sheaf` are definitionally
      -- equal.
      (G.biproductConstIsoTensorFree (R := Z.sheaf) (ULift.{u} (Fin r))).symm ≪≫
      biproduct.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) ↦ G)
        (g := fun _ : Fin r ↦ G) Equiv.ulift fun _ ↦ Iso.refl _
  -- The projection formula, then `f_*` preserving the finite biproduct.
  (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E.obj).app G ≪≫
    (pushforward f).mapIso e₂ ≪≫ (pushforward f).mapBiproduct _

end AlgebraicGeometry.Scheme.Hom
