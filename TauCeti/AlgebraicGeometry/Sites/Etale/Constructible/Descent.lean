/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.ConstructibleStratification.Descent

/-!
# Étale descent for constructible sheaves

Let `X` be a scheme and `Λ` a ring. An étale sheaf of `Λ`-modules on `X` is constructible if and
only if its pullbacks along a jointly surjective family of étale morphisms are constructible. There
is no finiteness hypothesis on `X`, on `Λ`, on the family or on its members.

The question is local, so it reduces to an étale surjection `f : U ⟶ X` of quasi-compact
quasi-separated schemes and a sheaf `F` on `X` such that `f^* F` is finite lisse on the strata of a
constructible stratification of `U`. By
`ConstructibleStratification.exists_isReduced_of_flat_of_surjective` there is a constructible
stratification of `X` with reduced strata, over each of which an étale surjection from a reduced
scheme factors through a stratum of `U`. So `F` is finite lisse on the strata by étale descent for
finite lisse sheaves.

## Main declarations

* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_of_etaleCover`: constructibility can be checked
  on a jointly surjective family of étale morphisms.
* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_of_etale_of_surjective`: the case of one
  surjective étale morphism.
* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_of_openCover`: the case of a Zariski open cover.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.
* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe u

open CategoryTheory Limits Topology Set.Notation AlgebraicGeometry Scheme

namespace AlgebraicGeometry.Scheme

variable {X U : Scheme.{u}}

section Etale

variable [QuasiSeparatedSpace X] [CompactSpace U] [QuasiSeparatedSpace U] (f : U ⟶ X) [Etale f]
  {Λ : Type u} [Ring Λ] {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- Étale descent of constructibility between quasi-compact quasi-separated schemes. -/
private theorem isConstructibleOn_top_of_etale_of_surjective [Surjective f]
    (hF : ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsConstructibleOn ⊤) :
    F.IsConstructibleOn ⊤ := by
  obtain ⟨T, hT⟩ := Sheaf.isConstructibleOn_iff.1 hF
  obtain ⟨S, hred, hS⟩ :=
    ConstructibleStratification.exists_isReduced_of_flat_of_surjective f T
  refine Sheaf.isConstructibleOn_iff.2 ⟨S, fun i ↦ ?_⟩
  obtain hi | hi := isEmpty_or_nonempty (S.Z i)
  · -- The empty family is an étale cover of an empty stratum.
    exact (Sheaf.isFiniteLisse_iff_of_etaleCover _ (U := fun _ : Empty ↦ S.Z i) (fun _ ↦ 𝟙 _)
      (Subsingleton.elim _ _)).2 fun k ↦ k.elim
  obtain ⟨O, j, hSO, hOj⟩ := hS i hi
  -- The étale cover of the stratum on which the pullback of `F` is finite lisse.
  let p : pullback (S.f i) (O.ι ≫ f) ⟶ S.Z i := pullback.fst _ _
  let q : pullback (S.f i) (O.ι ≫ f) ⟶ U := pullback.snd _ _ ≫ O.ι
  have hpq : p ≫ S.f i = q ≫ f := by simp [p, q, pullback.condition]
  have : Surjective p := by
    refine ⟨Set.range_eq_univ.1 ?_⟩
    rw [Pullback.range_fst, Set.eq_univ_iff_forall]
    intro z
    obtain ⟨v, hv, hvz⟩ := hSO ⟨z, rfl⟩
    exact ⟨⟨v, hv⟩, hvz⟩
  have : IsReduced (pullback (S.f i) (O.ι ≫ f)) := p.isReduced_of_smooth
  have hq : T.Factors q := by
    refine ConstructibleStratification.factors_iff.2
      ⟨j, q.exists_comp_eq_of_isImmersion_of_range_subset (T.f j) ?_⟩
    rintro _ ⟨y, rfl⟩
    refine hOj _ (pullback.snd (S.f i) (O.ι ≫ f) y).property ⟨p y, ?_⟩
    simpa [q] using congr($(hpq) y)
  refine (Sheaf.isFiniteLisse_iff_of_etale_of_surjective _ p).2 ?_
  exact (hq.isFiniteLisse hT).of_iso
    ((Hom.smallEtalePullbackSquareIso (S.f i) f q p _ hpq.symm).app F)

end Etale

section Descent

variable {Λ : Type u} [Ring Λ] {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- **Étale descent for constructible sheaves.** An étale sheaf of `Λ`-modules on `X` is
constructible if and only if its pullbacks along a jointly surjective family of étale morphisms
`u i : V i ⟶ X` are constructible. -/
theorem constructibleSheaf_iff_of_etaleCover {ι : Type*} {V : ι → Scheme.{u}}
    (u : ∀ i, V i ⟶ X) [∀ i, Etale (u i)] (hu : ⋃ i, Set.range (u i) = .univ) :
    X.constructibleSheaf Λ F ↔
      ∀ i, (V i).constructibleSheaf Λ (((u i).smallEtalePullback (ModuleCat.{u} Λ)).obj F) := by
  refine ⟨fun hF i ↦ constructibleSheaf_smallEtalePullback hF (u i),
    fun h ↦ constructibleSheaf_iff.2 fun W hW ↦ ?_⟩
  refine Sheaf.isConstructibleOn_of_isCompact hW.isCompact hW.isQuasiSeparated fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hu ▸ Set.mem_univ x)
  -- An affine open `V'` of `V i` around `y` which maps to `W`; its image is a quasi-compact open.
  obtain ⟨V', hV', hyV', hV'W⟩ :=
    exists_isAffineOpen_mem_and_subset (x := y) (U := u i ⁻¹ᵁ W) hx
  let W' : X.Opens := ⟨u i '' V', (u i).isOpenMap _ V'.isOpen⟩
  have hW'W : W' ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hV'W hz
  refine ⟨W', ⟨y, hyV', rfl⟩, hW'W, ?_⟩
  have : IsAffine V' := hV'
  have : QuasiSeparatedSpace W' :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ W'.isOpen).1 (hW.isQuasiSeparated.of_subset hW'W)
  -- The étale surjection `V' ⟶ W'`.
  let g : (V' : Scheme) ⟶ W' := (u i).resLE W' V' fun z hz ↦ ⟨z, hz, rfl⟩
  have hg : g ≫ W'.ι = V'.ι ≫ u i := (u i).resLE_comp_ι _
  -- Instance search does not unfold the local definition `W'`, so the instance is applied by name.
  have : Etale g := Etale.instResLE (u i) V' W' _
  have : Surjective g := (u i).surjective_resLE_of_subset_image _ subset_rfl
  rw [show W' = W'.ι ''ᵁ ⊤ by simp, Sheaf.isConstructibleOn_image_iff]
  refine isConstructibleOn_top_of_etale_of_surjective g ?_
  exact (constructibleSheaf_iff_isConstructibleOn_top.1
    (constructibleSheaf_smallEtalePullback (h i) V'.ι)).of_iso
    ((Hom.smallEtalePullbackSquareIso W'.ι (u i) V'.ι g _ hg.symm).app F)

/-- An étale sheaf of `Λ`-modules on `X` is constructible if and only if its pullback along a
surjective étale morphism `u : V ⟶ X` is constructible. -/
theorem constructibleSheaf_iff_of_etale_of_surjective {V : Scheme.{u}} (u : V ⟶ X) [Etale u]
    [Surjective u] :
    X.constructibleSheaf Λ F ↔
      V.constructibleSheaf Λ ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj F) :=
  (constructibleSheaf_iff_of_etaleCover (fun _ : Unit ↦ u)
    (by simp [Set.iUnion_const, u.surjective.range_eq])).trans (forall_const Unit)

/-- **Zariski descent for constructible sheaves.** An étale sheaf of `Λ`-modules on `X` is
constructible if and only if its restrictions to the pieces of an open cover `𝒰` of `X` are
constructible. -/
theorem constructibleSheaf_iff_of_openCover (𝒰 : X.OpenCover) :
    X.constructibleSheaf Λ F ↔
      ∀ i, (𝒰.X i).constructibleSheaf Λ (((𝒰.f i).smallEtalePullback (ModuleCat.{u} Λ)).obj F) :=
  constructibleSheaf_iff_of_etaleCover 𝒰.f
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨_, 𝒰.covers x⟩)

end Descent

end AlgebraicGeometry.Scheme
