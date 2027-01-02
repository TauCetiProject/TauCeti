/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Presheaf
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Glue

/-!
# The theta group is an fpqc sheaf of groups

Let `G` be a group scheme over `S` and `M` a quasi-coherent sheaf of modules on `G`, for instance a
line bundle. This file proves that the theta group of `M`, as the presheaf of groups
`thetaPresheaf M` on `S`-schemes, is a sheaf for the fpqc topology (`isSheaf_thetaPresheaf`).

An element over `T` is an automorphism of the pair `(G ×_S T, M_T)`, in the Grothendieck
construction of `X ↦ X.Modules`, over the translation by a `T`-point of `G`. Let `R` be a covering
sieve of `T` with a compatible family of elements. Their points glue to a `T`-point of `G`, because
the fpqc topology is subcanonical. The preimage of `R` in `G ×_S T` is a covering sieve, and the
automorphisms of the family define, over each of its members, a morphism to `(G ×_S T, M_T)` over
the translation by the glued point. By fpqc descent for morphisms of quasi-coherent modules these
glue to an endomorphism of `(G ×_S T, M_T)` over this translation. The endomorphism glued from the
inverses of the family is its inverse, by uniqueness.

## Main results

* `TauCeti.AlgebraicGeometry.isSheaf_thetaPresheaf`: the theta group of a quasi-coherent module is a
  sheaf of groups for the fpqc topology.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, the introduction to Chapter I,
  §5, for the theta group over a base.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open Pseudofunctor
open scoped Pseudofunctor.CoGrothendieck CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Over S} (M : G.left.Modules) {T : Over S}

section Local

variable {z z' : ∫ᶜ Descent.modulesPseudofunctor.{u}}

/-- The source of a morphism `q` to `(G ×_S T, M_T)`, as an `S`-scheme through `T`. -/
private noncomputable abbrev sourceOver (q : z ⟶ thetaPair M T) : Over S :=
  Over.mk ((q.base ≫ pullback.snd G.hom T.hom) ≫ T.hom)

/-- The morphism to `T` underlying a morphism `q` to `(G ×_S T, M_T)`. -/
private noncomputable abbrev sourceMap (q : z ⟶ thetaPair M T) : sourceOver M q ⟶ T :=
  Over.homMk (q.base ≫ pullback.snd G.hom T.hom)

/-- The graph of a morphism `q : z ⟶ (G ×_S T, M_T)`: the morphism from `z` to the base change of
`(G, M)` to the scheme underlying `z`. -/
private noncomputable def graph (q : z ⟶ thetaPair M T) :
    z ⟶ thetaPair M (sourceOver M q) :=
  CoGrothendieck.liftOfIsPullback (isPullback_thetaPairFst_base M _) (q ≫ thetaPairFst M T) (𝟙 _)
    (by simpa using q.base ≫= pullback.condition (f := G.hom) (g := T.hom))

/-- A morphism to `(G ×_S T, M_T)` is its graph followed by a transition morphism. -/
private theorem graph_comp_map (q : z ⟶ thetaPair M T) :
    graph M q ≫ thetaPairMap M (sourceMap M q) = q :=
  CoGrothendieck.hom_ext_of_isPullback (isPullback_thetaPairFst_base M _)
    (by simp [graph]) (by simp [graph])

/-- A morphism `k : z' ⟶ z` over `(G ×_S T, M_T)`, as a morphism of `S`-schemes. -/
private noncomputable abbrev sourceComp (k : z' ⟶ z) (q : z ⟶ thetaPair M T) :
    sourceOver M (k ≫ q) ⟶ sourceOver M q :=
  Over.homMk k.base

/-- The graphs of `k ≫ q` and of `q` are compatible. -/
private theorem graph_comp (k : z' ⟶ z) (q : z ⟶ thetaPair M T) :
    graph M (k ≫ q) ≫ thetaPairMap M (sourceComp M k q) = k ≫ graph M q :=
  CoGrothendieck.hom_ext_of_isPullback (isPullback_thetaPairFst_base M _)
    (by simp [graph]) (by simp [graph])

end Local

section Glue

variable {M} {R : Sieve T}
  {β : ((Over.pullback T.hom).obj G).left ⟶ ((Over.pullback T.hom).obj G).left}
  {α : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → (thetaPair M T' ⟶ thetaPair M T')}

variable (α) in
/-- The morphism `z ⟶ (G ×_S T, M_T)` determined by a family `α` of endomorphisms on a morphism
`q : z ⟶ (G ×_S T, M_T)` over a member of the sieve `R`: it is the member of the family on the graph
of `q`. -/
private noncomputable def glueHom {z : ∫ᶜ Descent.modulesPseudofunctor.{u}}
    (q : z ⟶ thetaPair M T) (hq : R (sourceMap M q)) : z ⟶ thetaPair M T :=
  graph M q ≫ α (sourceMap M q) hq ≫ thetaPairMap M (sourceMap M q)

/-- If the family lies over the restrictions of `β`, then `glueHom α q` lies over `q ≫ β`. -/
private theorem glueHom_base
    (hβ : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
      (α f hf).base ≫ (thetaPairMap M f).base = (thetaPairMap M f).base ≫ β)
    {z : ∫ᶜ Descent.modulesPseudofunctor.{u}} (q : z ⟶ thetaPair M T) (hq : R (sourceMap M q)) :
    (glueHom α q hq).base = q.base ≫ β := by
  have h := congrArg CoGrothendieck.Hom.base (graph_comp_map M q)
  simp only [CoGrothendieck.categoryStruct_comp_base] at h
  simp only [glueHom, CoGrothendieck.categoryStruct_comp_base]
  rw [hβ, reassoc_of% h]

/-- If the family is compatible with the transition morphisms, `glueHom α` is compatible with
precomposition. -/
private theorem glueHom_comp
    (hα : ∀ ⦃T'' T' : Over S⦄ (g : T'' ⟶ T') (f : T' ⟶ T) (hf : R f),
      α (g ≫ f) (R.downward_closed hf g) ≫ thetaPairMap M g = thetaPairMap M g ≫ α f hf)
    {z' z : ∫ᶜ Descent.modulesPseudofunctor.{u}} (k : z' ⟶ z) (q : z ⟶ thetaPair M T)
    (hq : R (sourceMap M q)) (hq' : R (sourceMap M (k ≫ q))) :
    glueHom α (k ≫ q) hq' = k ≫ glueHom α q hq := by
  have h₁ : sourceMap M (k ≫ q) = sourceComp M k q ≫ sourceMap M q := by
    ext
    simp
  have h₂ := hα (sourceComp M k q) (sourceMap M q) hq
  simp only [glueHom, h₁, thetaPairMap_comp]
  rw [reassoc_of% h₂, reassoc_of% graph_comp M k q]

/-- On the transition morphism of a member `f` of `R`, `glueHom α` is the member `α f` of the
family. -/
private theorem glueHom_thetaPairMap
    (hα : ∀ ⦃T'' T' : Over S⦄ (g : T'' ⟶ T') (f : T' ⟶ T) (hf : R f),
      α (g ≫ f) (R.downward_closed hf g) ≫ thetaPairMap M g = thetaPairMap M g ≫ α f hf)
    {T' : Over S} (f : T' ⟶ T) (hf : R f) (hf' : R (sourceMap M (thetaPairMap M f))) :
    glueHom α (thetaPairMap M f) hf' = α f hf ≫ thetaPairMap M f := by
  let g : sourceOver M (thetaPairMap M f) ⟶ T' :=
    Over.homMk (pullback.snd G.hom T'.hom) (by simp)
  have hg : sourceMap M (thetaPairMap M f) = g ≫ f := by
    ext
    simp [g]
  have hg' : graph M (thetaPairMap M f) ≫ thetaPairMap M g = 𝟙 _ :=
    CoGrothendieck.hom_ext_of_isPullback (isPullback_thetaPairFst_base M _)
      (by simp [graph]) (by simp [graph, g])
  have h := hα g f hf
  simp only [glueHom, hg, thetaPairMap_comp]
  rw [reassoc_of% h, reassoc_of% hg']

/-- The transition morphism of a member of `R` lies over a member of `R`. -/
private theorem sourceMap_thetaPairMap_mem {T' : Over S} {f : T' ⟶ T} (hf : R f) :
    R (sourceMap M (thetaPairMap M f)) := by
  have h : sourceMap M (thetaPairMap M f) =
      (Over.homMk (pullback.snd G.hom T'.hom) (by simp) :
        sourceOver M (thetaPairMap M f) ⟶ T') ≫ f := by
    ext
    simp
  rw [h]
  exact R.downward_closed hf _

/-- **Gluing endomorphisms of `(G ×_S T, M_T)`.** Let `R` be an fpqc covering sieve of `T` and `β`
an endomorphism of the scheme `G ×_S T`. Endomorphisms `α f` of `(G ×_S T', M_{T'})` for the members
`f : T' ⟶ T` of `R`, over the restrictions of `β` and compatible with the transition morphisms, are
the restrictions of a unique endomorphism of `(G ×_S T, M_T)` over `β`. -/
private theorem existsUnique_endomorphism [M.IsQuasicoherent]
    (hR : R ∈ (Scheme.fpqcTopology.over S) T)
    (hβ : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
      (α f hf).base ≫ (thetaPairMap M f).base = (thetaPairMap M f).base ≫ β)
    (hα : ∀ ⦃T'' T' : Over S⦄ (g : T'' ⟶ T') (f : T' ⟶ T) (hf : R f),
      α (g ≫ f) (R.downward_closed hf g) ≫ thetaPairMap M g = thetaPairMap M g ≫ α f hf) :
    ∃! φ : thetaPair M T ⟶ thetaPair M T, φ.base = β ∧
      ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
        thetaPairMap M f ≫ φ = α f hf ≫ thetaPairMap M f := by
  -- Glue along the preimage of `R` in `G ×_S T`.
  let R' : Sieve ((Over.pullback T.hom).obj G).left :=
    (Sieve.overEquiv T R).pullback (pullback.snd G.hom T.hom)
  have hR' : R' ∈ Scheme.fpqcTopology _ := Scheme.fpqcTopology.pullback_stable _
    ((GrothendieckTopology.mem_over_iff _ _).1 hR)
  have hmem {z : ∫ᶜ Descent.modulesPseudofunctor.{u}} (q : z ⟶ thetaPair M T) :
      R' q.base ↔ R (sourceMap M q) :=
    -- `R' q.base` is membership of `q.base ≫ pullback.snd _ _` in `Sieve.overEquiv T R`, and
    -- `sourceMap M q` is the morphism of `Over S` with this underlying morphism.
    Sieve.overEquiv_iff R _
  have hiff (φ : thetaPair M T ⟶ thetaPair M T) :
      (∀ ⦃z : ∫ᶜ Descent.modulesPseudofunctor.{u}⦄ (q : z ⟶ thetaPair M T) (hq : R' q.base),
          q ≫ φ = glueHom α q ((hmem q).1 hq)) ↔
      ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
        thetaPairMap M f ≫ φ = α f hf ≫ thetaPairMap M f := by
    refine ⟨fun H T' f hf ↦ ?_, fun H z q hq ↦ ?_⟩
    · exact (H _ ((hmem _).2 (sourceMap_thetaPairMap_mem hf))).trans
        (glueHom_thetaPairMap hα f hf _)
    · conv_lhs => rw [← graph_comp_map M q]
      rw [Category.assoc, H _ ((hmem q).1 hq), glueHom]
  have hQ : ((Descent.modulesPseudofunctor.map β.op.toLoc).toFunctor.obj
      (thetaModule M T) : ((Over.pullback T.hom).obj G).left.Modules).IsQuasicoherent := by
    rw [Descent.modulesPseudofunctor_map_toFunctor]
    infer_instance
  simpa only [hiff] using CoGrothendieck.existsUnique_hom_of_isSheafFor
    (x := thetaPair M T) (y := thetaPair M T) β
    (Descent.isSheafFor_presheafHom_of_mem_fpqcTopology _ _ hR')
    (fun _ q hq ↦ glueHom α q ((hmem q).1 hq)) (fun _ q _ ↦ glueHom_base hβ q _)
    (fun _ _ k q _ ↦ glueHom_comp hα k q _ _)

end Glue

section ThetaGroup

variable [GrpObj G] {R : Sieve T}

variable {M} in
/-- Gluing the automorphisms underlying a compatible family `a` of elements of the theta group whose
points are the restrictions of a `T`-point `p` of `G`. -/
private theorem existsUnique_hom_of_family [M.IsQuasicoherent]
    (hR : R ∈ (Scheme.fpqcTopology.over S) T)
    (a : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → thetaGroup (thetaModule M T')) (p : T ⟶ G)
    (hp : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f), thetaPresheafPoint (a f hf) = f ≫ p)
    (ha : ∀ ⦃T'' T' : Over S⦄ (g : T'' ⟶ T') (f : T' ⟶ T) (hf : R f),
      a (g ≫ f) (R.downward_closed hf g) = thetaRestrict M g (a f hf)) :
    ∃! φ : thetaPair M T ⟶ thetaPair M T,
      φ.base = (leftTranslation ((Over.sectionsMulEquivPoints G T).symm p)).hom.left ∧
      ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
        thetaPairMap M f ≫ φ = thetaGroupHom (a f hf) ≫ thetaPairMap M f :=
  existsUnique_endomorphism (α := fun _ f hf ↦ thetaGroupHom (a f hf)) hR
    (fun _ f hf ↦ by
      rw [thetaGroupHom_base]
      simpa only [thetaPairMap_base] using Over.leftTranslation_hom_left_comp_mapSnd f (by
        rw [← thetaPresheafPoint_def, hp, MulEquiv.apply_symm_apply]))
    (fun _ _ g f hf ↦ by rw [ha, thetaGroupHom_thetaRestrict_comp])

variable {M} in
/-- Morphisms glued from two families of elements of the theta group that are inverse to each other
compose to the identity. -/
private theorem comp_eq_id_of_family [M.IsQuasicoherent]
    (hR : R ∈ (Scheme.fpqcTopology.over S) T)
    {a b : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → thetaGroup (thetaModule M T')}
    (hab : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f), a f hf * b f hf = 1) {p r : T ⟶ G}
    (hpr : r * p = 1) {φ χ : thetaPair M T ⟶ thetaPair M T}
    (hφ : φ.base = (leftTranslation ((Over.sectionsMulEquivPoints G T).symm p)).hom.left)
    (hφa : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
      thetaPairMap M f ≫ φ = thetaGroupHom (a f hf) ≫ thetaPairMap M f)
    (hχ : χ.base = (leftTranslation ((Over.sectionsMulEquivPoints G T).symm r)).hom.left)
    (hχb : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
      thetaPairMap M f ≫ χ = thetaGroupHom (b f hf) ≫ thetaPairMap M f) :
    φ ≫ χ = 𝟙 _ := by
  refine (existsUnique_hom_of_family hR (fun _ _ _ ↦ 1) 1 (fun _ f _ ↦ by simp)
    (fun _ _ g f _ ↦ by simp)).unique ⟨?_, fun _ f hf ↦ ?_⟩ ⟨?_, fun _ f _ ↦ ?_⟩
  · rw [CoGrothendieck.categoryStruct_comp_base, hφ, hχ, ← Over.comp_left,
      leftTranslation_hom_comp_leftTranslation_hom, ← map_mul, hpr]
  · rw [reassoc_of% hφa f hf, hχb f hf, ← thetaGroupHom_mul_assoc, hab]
  · rw [map_one, leftTranslation_one_hom]
    simp
  · rw [thetaGroupHom_one, Category.comp_id, Category.id_comp]

variable {M} in
/-- A compatible family of elements of the theta group over an fpqc covering sieve of `T` comes from
a unique element over `T`. -/
private theorem existsUnique_thetaRestrict_eq [M.IsQuasicoherent]
    (hR : R ∈ (Scheme.fpqcTopology.over S) T)
    (a : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → thetaGroup (thetaModule M T'))
    (ha : ∀ ⦃T'' T' : Over S⦄ (g : T'' ⟶ T') (f : T' ⟶ T) (hf : R f),
      a (g ≫ f) (R.downward_closed hf g) = thetaRestrict M g (a f hf)) :
    ∃! y : thetaGroup (thetaModule M T), ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
      thetaRestrict M f y = a f hf := by
  have hG : Presieve.IsSheafFor (yoneda.obj G) R.arrows :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ R hR
  -- Glue the underlying points of `G`. The presheaf `yoneda.obj G` restricts a point along `f` by
  -- precomposition with `f`, by definition.
  obtain ⟨p, hp⟩ : ∃ p : T ⟶ G, ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f),
      thetaPresheafPoint (a f hf) = f ≫ p := by
    obtain ⟨p, hp, -⟩ := hG (fun _ f hf ↦ thetaPresheafPoint (a f hf))
      ((Presieve.compatible_iff_sieveCompatible _).2 fun _ _ f g hf ↦
        (congrArg thetaPresheafPoint (ha g f hf)).trans (thetaPresheafPoint_thetaRestrict M g _))
    exact ⟨p, fun _ f hf ↦ (hp f hf).symm⟩
  -- Glue the automorphisms of the family, and their inverses.
  obtain ⟨φ, ⟨hφ, hφa⟩, huniq⟩ := existsUnique_hom_of_family hR a p hp ha
  obtain ⟨χ, ⟨hχ, hχa⟩, -⟩ := existsUnique_hom_of_family hR (fun _ f hf ↦ (a f hf)⁻¹) p⁻¹
    (fun _ f hf ↦ by rw [GrpObj.comp_inv, ← hp f hf, thetaPresheafPoint_inv])
    (fun _ _ g f hf ↦ by rw [ha, map_inv])
  have : IsIso φ :=
    ⟨χ, comp_eq_id_of_family hR (fun _ _ _ ↦ _root_.mul_inv_cancel _) (_root_.inv_mul_cancel p)
      hφ hφa hχ hχa, comp_eq_id_of_family hR (fun _ _ _ ↦ _root_.inv_mul_cancel _)
        (_root_.mul_inv_cancel p) hχ hχa hφ hφa⟩
  obtain ⟨y, rfl, -⟩ := exists_thetaGroupHom_eq hφ
  refine ⟨y, fun T' f hf ↦ ((eq_thetaRestrict_iff M).2 (hφa f hf).symm).symm, fun y' h ↦ ?_⟩
  refine thetaGroupHom_injective (huniq _ ⟨?_, fun T' f hf ↦ ?_⟩)
  · rw [thetaGroupHom_base]
    congr 3
    rw [MulEquiv.eq_symm_apply, ← thetaPresheafPoint_def]
    refine hG.isSeparatedFor.ext fun _ f hf ↦ ?_
    -- The restriction of a section of `yoneda.obj G` along `f` is its composite with `f`.
    exact (thetaPresheafPoint_thetaRestrict M f y').symm.trans
      ((congrArg thetaPresheafPoint (h f hf)).trans (hp f hf))
  · rw [← thetaGroupHom_thetaRestrict_comp, h f hf]

/-- **The theta group of a quasi-coherent module is a sheaf of groups** on `S`-schemes for the fpqc
topology. -/
theorem isSheaf_thetaPresheaf [M.IsQuasicoherent] :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (thetaPresheaf M) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  -- The sections of the underlying presheaf of types over `T` are the elements of the theta group
  -- of `thetaModule M T`, and its restriction maps are `thetaRestrict`, by the definition of
  -- `thetaPresheaf`.
  exact fun T R hR x hx ↦ existsUnique_thetaRestrict_eq hR (fun _ f hf ↦ x f hf)
    fun _ _ g f hf ↦ hx.to_sieveCompatible f g hf

end ThetaGroup

end TauCeti.AlgebraicGeometry
