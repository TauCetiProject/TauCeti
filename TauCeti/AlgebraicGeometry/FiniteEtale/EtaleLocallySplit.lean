/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.FiniteEtale.Limits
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
`A` is the trivial cover with fibre `ι` (`TauCeti.FiniteEtaleScheme.ofHomSpecAlgebraMapPiIso`,
in `TauCeti.AlgebraicGeometry.FiniteEtale.Limits`). In these terms the splitting says that
every finite étale `S`-scheme becomes a trivial cover after base change to an affine étale
neighbourhood of any point (`TauCeti.FiniteEtaleScheme.exists_pullback_iso_trivialCover`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_split_etaleLocally`: a finite étale morphism is, over an
  affine étale neighbourhood of any point, the spectrum of a finite product of copies of the
  neighbourhood's coordinate ring.
* `TauCeti.FiniteEtaleScheme.exists_pullback_iso_trivialCover`: every finite étale `S`-scheme is
  étale locally a trivial cover.
* `AlgebraicGeometry.Scheme.Hom.exists_sections_etaleLocally`: a finite étale morphism has, over an
  affine étale neighbourhood of any point, finitely many sections exhibiting its source as a
  coproduct of copies of the neighbourhood.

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

/-- **Finite étale schemes are étale locally trivial.** Every finite étale `S`-scheme becomes a
trivial cover after base change to an affine étale neighbourhood of any given point of `S`. -/
@[stacks 04HN]
theorem exists_pullback_iso_trivialCover {S : Scheme.{u}} (X : FiniteEtaleScheme S) (s : S) :
    ∃ (A : CommRingCat.{u}) (g : Spec A ⟶ S), Etale g ∧ ∃ a : Spec A, g a = s ∧
      ∃ (M : Type u) (_ : Finite M), Nonempty ((pullback g).obj X ≅ trivialCover (Spec A) M) := by
  obtain ⟨A, g, hg, a, ha, n, ⟨e⟩⟩ := X.obj.hom.exists_split_etaleLocally s
  exact ⟨A, g, hg, a, ha, ULift.{u} (Fin n), inferInstance,
    -- `(Over.pullback g).obj X.obj` is `Over.mk (pullback.snd X.obj.hom g)` by definition of
    -- `Over.pullback`, which is the source of `e`.
    ⟨ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj g X) ≪≫ e ≪≫
        TauCeti.AlgebraicGeometry.overSpecIsoOfAlgEquiv
          (AlgEquiv.piCongrLeft A (fun _ ↦ A) Equiv.ulift.symm) ≪≫ eqToIso (ofHom_obj _).symm) ≪≫
      ofHomSpecAlgebraMapPiIso A (ULift.{u} (Fin n))⟩⟩

end TauCeti.FiniteEtaleScheme

namespace AlgebraicGeometry.Scheme.Hom

/-- Over an affine étale neighbourhood `g : Spec A ⟶ T` of any point of `T`, the base change of a
finite étale morphism `p : Z ⟶ T` is a coproduct of copies of `Spec A`, with inclusions finitely
many sections of it. -/
theorem exists_sections_etaleLocally {Z T : Scheme.{u}} (p : Z ⟶ T) [IsFinite p] [Etale p]
    (t : T) :
    ∃ (A : CommRingCat.{u}) (g : Spec A ⟶ T), Etale g ∧ (∃ a, g a = t) ∧
      ∃ (M : Type u) (_ : Finite M) (σ : M → (Spec A ⟶ pullback p g)),
        (∀ m, σ m ≫ pullback.snd p g = 𝟙 _) ∧
          Nonempty (IsColimit (Cofan.mk (pullback p g) σ)) := by
  let X := TauCeti.FiniteEtaleScheme.ofHom p
  obtain ⟨A, g, hg, a, ha, M, hM, ⟨e⟩⟩ := X.exists_pullback_iso_trivialCover t
  let F := (TauCeti.finiteEtaleSchemeProperty (Spec A)).ι ⋙ Over.forget _
  let i (m : M) := TauCeti.FiniteEtaleScheme.trivialCover.ι (Spec A) M m ≫ e.inv
  -- The objects over `Spec A` underlying the bundled base change of `p` and the bundled identity.
  let c : (Over.pullback g).obj (Over.mk p) ≅ ((TauCeti.FiniteEtaleScheme.pullback g).obj X).obj :=
    eqToIso (by
      rw [TauCeti.FiniteEtaleScheme.pullback_obj_obj, TauCeti.FiniteEtaleScheme.ofHom_obj])
  let c₀ : Over.mk (𝟙 (Spec A)) ≅ (TauCeti.FiniteEtaleScheme.ofHom (𝟙 (Spec A))).obj :=
    eqToIso (TauCeti.FiniteEtaleScheme.ofHom_obj _).symm
  let σ (m : M) : Over.mk (𝟙 (Spec A)) ⟶ (Over.pullback g).obj (Over.mk p) :=
    c₀.hom ≫ (i m).hom ≫ c.inv
  refine ⟨A, g, hg, ⟨a, ha⟩, M, hM, fun m ↦ (σ m).left, fun m ↦ Over.w (σ m), ?_⟩
  have hc : IsColimit (Cofan.mk ((TauCeti.FiniteEtaleScheme.pullback g).obj X) i) :=
    (TauCeti.FiniteEtaleScheme.trivialCover.isColimit (Spec A) M).ofIsoColimit
      (Cofan.ext e.symm fun _ ↦ rfl)
  let α : (Discrete.functor fun _ : M ↦ (TauCeti.FiniteEtaleScheme.ofHom (𝟙 (Spec A))).obj.left) ≅
      Discrete.functor fun _ : M ↦ Spec A :=
    Discrete.natIso fun _ ↦ (Over.forget _).mapIso c₀.symm
  exact ⟨IsColimit.equivOfNatIsoOfIso α (Cofan.mk _ fun m ↦ (i m).hom.left)
    (Cofan.mk ((Over.pullback g).obj (Over.mk p)).left fun m ↦ (σ m).left)
    (Cocone.ext ((Over.forget _).mapIso c.symm) fun m ↦ by simp [σ, α])
    (isColimitCofanMkObjOfIsColimit F _ _ hc)⟩

end AlgebraicGeometry.Scheme.Hom
