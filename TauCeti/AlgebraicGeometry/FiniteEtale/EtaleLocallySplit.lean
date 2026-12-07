/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.FiniteEtale.Limits
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.RingTheory.Etale.LocallySplit

/-!
# Finite étale morphisms split étale locally

Every finite étale morphism becomes a finite disjoint union of copies of the base on an
affine étale neighbourhood of each base point. The splitting is stated as an isomorphism in
the over-category with the spectrum of a finite product of copies of the neighbourhood's
coordinate ring. Thus it includes the scheme structures, not just the underlying points.
The empty cover is allowed, and no Noetherian hypothesis is needed.

The proof uses the affine comparison for finite étale schemes and the affine neighbourhood
splitting theorem `TauCeti.Algebra.Etale.exists_isFiniteSplit_etaleNeighborhood`.

Over an affine scheme `Spec A`, the spectrum of the product `ι → A` of finitely many copies of
`A` is the coproduct of `ι` copies of `Spec A` among finite étale `Spec A`-schemes
(`TauCeti.FiniteEtaleScheme.isColimitSpecPiCofan`), so it is the trivial cover with fibre `ι`
(`TauCeti.FiniteEtaleScheme.ofHomSpecAlgebraMapPiIso`). In these terms the splitting says that
every finite étale `S`-scheme becomes a trivial cover after base change to an affine étale
neighbourhood of any point (`TauCeti.FiniteEtaleScheme.exists_pullback_iso_trivialCover`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_split_etaleLocally`: a finite étale morphism is, over an
  affine étale neighbourhood of any point, the spectrum of a finite product of copies of the
  neighbourhood's coordinate ring.
* `TauCeti.FiniteEtaleScheme.ofHomSpecAlgebraMapPiIso`: `Spec (ι → A)` is the trivial cover of
  `Spec A` with fibre `ι`.
* `TauCeti.FiniteEtaleScheme.exists_pullback_iso_trivialCover`: every finite étale `S`-scheme is
  étale locally a trivial cover.

## References

* [Stacks Project, Lemma 41.18.3](https://stacks.math.columbia.edu/tag/04HN).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A finite étale morphism is a finite disjoint union of copies of the base after passage to
an affine étale neighbourhood of any given base point. The splitting is over that neighbourhood,
and `g a = s` guarantees that the neighbourhood contains a point over the prescribed point. -/
@[stacks 04HN]
theorem exists_split_etaleLocally {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] [Etale f]
    (s : S) :
    ∃ (A : CommRingCat.{u}) (g : Spec A ⟶ S), Etale g ∧
      ∃ (a : Spec A), g a = s ∧ ∃ n : ℕ,
        Nonempty (Over.mk (pullback.snd f g) ≅
          Over.mk (Spec.algebraMap A (Fin n → A))) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let R := Γ(S, U)
  let j : Spec R ⟶ S := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  obtain ⟨p, hp⟩ : s ∈ Set.range j := by
    rw [hU.range_fromSpec]
    exact hsU
  let f₀ := pullback.snd f j
  obtain ⟨B, ⟨e₀⟩⟩ := f₀.exists_finiteEtale_algebra
  obtain ⟨T, _, _, _, q, hq, hT⟩ :=
    TauCeti.Algebra.Etale.exists_isFiniteSplit_etaleNeighborhood R B.obj p
  obtain ⟨n, ⟨φ⟩⟩ := hT.nonempty_algEquiv_fun
  let t := Spec.algebraMap R T
  let g := t ≫ j
  have : Etale t :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : Etale g := inferInstanceAs (Etale (t ≫ j))
  refine ⟨.of T, g, inferInstance, q, ?_, n, ?_⟩
  · calc
      g q = j (t q) := Scheme.Hom.comp_apply t j q
      _ = j (PrimeSpectrum.comap (algebraMap R T) q) :=
        congrArg j (Spec.map_apply (CommRingCat.ofHom (algebraMap R T)) q)
      _ = s := (congrArg j hq).trans hp
  · let e₁ :=
      TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv R B.obj T (Fin n → T) φ
    exact ⟨((Over.pullbackComp t j).app (Over.mk f)) ≪≫
      ((Over.pullback t).mapIso e₀).symm ≪≫ e₁⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.FiniteEtaleScheme

section SpecPi

variable (A : Type u) [CommRing A] (ι : Type u) [Finite ι]

/-- The inclusion of the `i`-th copy of `Spec A` into `Spec (ι → A)`, as a morphism of finite
étale `Spec A`-schemes: the spectrum of the `i`-th projection `(ι → A) → A`. -/
noncomputable def specPiι (i : ι) :
    ofHom (𝟙 (Spec (.of A))) ⟶ ofHom (Spec.algebraMap A (ι → A)) :=
  -- `ofHom f` has underlying object `Over.mk f` only up to unfolding, so the morphism is built
  -- in `Over (Spec A)` with that source and target.
  ObjectProperty.homMk (show Over.mk (𝟙 (Spec (.of A))) ⟶ Over.mk (Spec.algebraMap A (ι → A)) from
    Over.homMk (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ A) i))) (by
      have h : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ A) i)) ≫
          Spec.algebraMap A (ι → A) = 𝟙 (Spec (.of A)) := by
        rw [← Spec.map_comp, ← Spec.map_id]
        rfl
      exact h))

/-- The underlying morphism of schemes of `specPiι A ι i` is the spectrum of the `i`-th
projection. -/
@[simp]
theorem specPiι_hom_left (i : ι) :
    (specPiι A ι i).hom.left = Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ A) i)) :=
  (rfl)

/-- `Spec (ι → A)` is the coproduct of `ι` copies of `Spec A` among finite étale
`Spec A`-schemes, with the inclusions `specPiι`. -/
noncomputable def isColimitSpecPiCofan :
    IsColimit (Cofan.mk (ofHom (Spec.algebraMap A (ι → A))) (specPiι A ι)) := by
  let F := (finiteEtaleSchemeProperty (Spec (.of A))).ι ⋙ Over.forget (Spec (.of A))
  -- The map out of the coproduct of schemes is Mathlib's `sigmaSpec`, an isomorphism since `ι`
  -- is finite.
  have hσ : IsIso (Sigma.desc fun i ↦ F.map (specPiι A ι i)) :=
    inferInstanceAs (IsIso (sigmaSpec fun _ : ι ↦ CommRingCat.of A))
  have hc : IsColimit (Cofan.mk (F.obj (ofHom (Spec.algebraMap A (ι → A))))
      fun i ↦ F.map (specPiι A ι i)) :=
    Cofan.isColimitOfIsIsoSigmaDesc (f := fun _ : ι ↦ Spec (.of A)) _ (hc := hσ)
  exact isColimitOfReflects F ((isColimitMapCoconeCofanMkEquiv F _ _).symm hc)

/-- Over an affine scheme `Spec A`, the spectrum of the product `ι → A` of `ι` copies of `A` is
the trivial cover of `Spec A` with fibre `ι`. -/
noncomputable def ofHomSpecAlgebraMapPiIso :
    ofHom (Spec.algebraMap A (ι → A)) ≅ trivialCover (Spec (.of A)) ι :=
  (isColimitSpecPiCofan A ι).coconePointUniqueUpToIso (trivialCover.isColimit _ ι)

/-- `ofHomSpecAlgebraMapPiIso` sends the `i`-th factor of `Spec (ι → A)` to the `i`-th sheet of
the trivial cover. -/
@[reassoc (attr := simp)]
theorem specPiι_comp_ofHomSpecAlgebraMapPiIso_hom (i : ι) :
    specPiι A ι i ≫ (ofHomSpecAlgebraMapPiIso A ι).hom = trivialCover.ι _ ι i :=
  (isColimitSpecPiCofan A ι).comp_coconePointUniqueUpToIso_hom _ ⟨i⟩

end SpecPi

/-- Reindexing the factors of `Fin n → A` along `ULift` does not change its spectrum over
`Spec A`. -/
private noncomputable def overSpecPiULiftIso (A : Type u) [CommRing A] (n : ℕ) :
    Over.mk (Spec.algebraMap A (Fin n → A)) ≅ Over.mk (Spec.algebraMap A (ULift.{u} (Fin n) → A)) :=
  Over.isoMk (Scheme.Spec.mapIso
      (AlgEquiv.piCongrLeft A (fun _ ↦ A) Equiv.ulift).toRingEquiv.toCommRingCatIso.op) (by
    simp only [Over.mk_hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Spec.algebraMap,
      ← Spec.map_comp]
    -- The two ring maps agree since `AlgEquiv.piCongrLeft` is an `A`-algebra map.
    congr 1)

/-- **Finite étale schemes are étale locally trivial.** Every finite étale `S`-scheme becomes a
trivial cover after base change to an affine étale neighbourhood of any given point of `S`. -/
@[stacks 04HN]
theorem exists_pullback_iso_trivialCover {S : Scheme.{u}} (X : FiniteEtaleScheme S) (s : S) :
    ∃ (A : CommRingCat.{u}) (g : Spec A ⟶ S), Etale g ∧ ∃ a : Spec A, g a = s ∧
      ∃ (M : Type u) (_ : Finite M), Nonempty ((pullback g).obj X ≅ trivialCover (Spec A) M) := by
  obtain ⟨A, g, hg, a, ha, n, ⟨e⟩⟩ := X.obj.hom.exists_split_etaleLocally s
  exact ⟨A, g, hg, a, ha, ULift.{u} (Fin n), inferInstance,
    ⟨(finiteEtaleSchemeProperty _).fullyFaithfulι.preimageIso
        (Y := ofHom (Spec.algebraMap A (ULift.{u} (Fin n) → A)))
        (e ≪≫ overSpecPiULiftIso A n) ≪≫
      ofHomSpecAlgebraMapPiIso A (ULift.{u} (Fin n))⟩⟩

end TauCeti.FiniteEtaleScheme
