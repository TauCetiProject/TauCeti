/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Subbundle
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor

/-!
# Duality of relative Grassmannians

Let `E` be a finite locally free sheaf of constant rank `k + l` on a scheme `X`, with dual `E^∨`,
and let `G(k, E)` be the relative Grassmannian of rank-`k` quotients of `E`. This file constructs
the isomorphism `G(k, E) ≅ G(l, E^∨)` over `X` that sends a quotient to the dual of its kernel.

On points, let `0 → K → g^* E → Q → 0` be a short exact sequence of finite locally free sheaves on
`T`, for a morphism `g : T ⟶ X`, with `Q` of rank `k`. The point of `G(k, E)` classifying `Q` goes
to the point of `G(l, E^∨)` classifying the restriction of functionals `g^* E^∨ ⟶ K^∨`
(`AlgebraicGeometry.Scheme.Modules.Hom.pullbackDualMap`). The inverse sends the point classifying
the cokernel of `L ⟶ g^* E^∨` to the point classifying `g^* E ≅ g^* E^∨∨ ⟶ L^∨`.

For the Grassmannian scheme of a finite projective module over a ring, the analogous isomorphism is
`Module.Grassmannian.schemeDualIso`, given by annihilators.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `grassmannianDualIso E h`: the isomorphism `G(k, E) ≅ G(l, E^∨)`.
* `grassmannianDualIsoHomUniversalQuotientIso`: it pulls the universal quotient of `E^∨` back to the
  dual of the universal subbundle of `E`.
* `grassmannianDualIsoInvUniversalQuotientIso`: its inverse pulls the universal quotient of `E` back
  to the dual of the universal subbundle of `E^∨`.

## Main results

In the same namespace:

* `comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom`: the composite of a morphism to
  `G(k, E)` with the isomorphism, in terms of the subbundle that the morphism classifies.
* `grassmannianClassifyingHom_comp_grassmannianDualIso_hom`: the isomorphism sends the point
  classifying `Q` to the point classifying `K^∨`, for a short exact sequence as above.
* The same two statements for the inverse.
* `grassmannianDualIso_hom_eq_grassmannianClassifyingHom`: the quotient that the isomorphism itself
  classifies.
* `grassmannianDualIso_inv_eq_hom_comp_grassmannianComap`: the inverse, in terms of the isomorphism
  for `E^∨` and `E ≅ E^∨∨`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.1, for
  vector spaces.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) {k l : ℕ}

/-- Restriction of functionals to the subbundle of `g^* E` classified by a morphism to `G(k, E)` is
an epimorphism `g^* E^∨ ⟶ K^∨`. -/
instance epi_pullbackDualMap_grassmannianClassifiedKernelι (g : T ⟶ X)
    (f : T ⟶ grassmannian E.obj k) (hf : f ≫ grassmannianToBase E.obj k = g) :
    Epi (g.grassmannianClassifiedKernelι f hf).pullbackDualMap :=
  (g.shortExact_grassmannianClassifiedKernel f hf).epi_pullbackDualMap
    E.property (g.grassmannianClassifiedQuotient f hf).property

/-- If `E` has rank `k + l` at `g x`, the dual of the subbundle of `g^* E` classified by a morphism
to `G(k, E)` has rank `l` at `x`. -/
theorem rank_dual_grassmannianClassifiedSubbundle (g : T ⟶ X) (f : T ⟶ grassmannian E.obj k)
    (hf : f ≫ grassmannianToBase E.obj k = g) {x : T} (h : E.rank (g x) = k + l) :
    (E.grassmannianClassifiedSubbundle g f hf).dual.rank x = l :=
  rank_dual_apply_of_shortExact_pullback (K := E.grassmannianClassifiedSubbundle g f hf)
    (g.shortExact_grassmannianClassifiedKernel f hf) h
    (g.rank_grassmannianClassifiedQuotient f hf x)

section Hom

variable (h : ∀ x, E.rank x = k + l) {g : T ⟶ X}

/-- The morphism `G(k, E) ⟶ G(l, E^∨)` classifying the dual of the universal subbundle. -/
private def grassmannianDualHom : grassmannian E.obj k ⟶ grassmannian E.dual.obj l :=
  (grassmannianUniversalKernelι E.obj k).pullbackDualMap.grassmannianClassifyingHom
    (Q := (E.grassmannianUniversalSubbundle k).dual)
    fun _ ↦ E.rank_dual_grassmannianClassifiedSubbundle _ _ _ (h _)

private theorem comp_grassmannianDualHom (f : T ⟶ grassmannian E.obj k)
    (hf : f ≫ grassmannianToBase E.obj k = g) :
    f ≫ E.grassmannianDualHom h =
      (g.grassmannianClassifiedKernelι f hf).pullbackDualMap.grassmannianClassifyingHom
        (Q := (E.grassmannianClassifiedSubbundle g f hf).dual)
        fun x ↦ E.rank_dual_grassmannianClassifiedSubbundle g f hf (h (g x)) := by
  -- the pullback along `f` of the universal subbundle is the classified subbundle
  let u := Scheme.Hom.grassmannianUniversalKernelPullbackIso f hf
  -- so the pullback of its dual is the dual of the classified subbundle
  let v := pullbackInternalDualIso f (E.grassmannianUniversalSubbundle k) ≪≫
    u.symm.ihomCongrLeft.app (𝟙_ T.Modules)
  rw [grassmannianDualHom]
  refine Scheme.Modules.Hom.comp_grassmannianClassifyingHom
    (Q := (E.grassmannianUniversalSubbundle k).dual)
    (Q' := (E.grassmannianClassifiedSubbundle g f hf).dual) _ _ f hf _ _ v ?_
  have hv : v.hom = f.pullbackInternalDualComparison (E.grassmannianUniversalSubbundle k).obj ≫
      (pre u.hom).app (𝟙_ T.Modules) := by
    rw [Iso.trans_hom, pullbackInternalDualIso_hom, Iso.app_hom, Iso.ihomCongrLeft_hom,
      Iso.symm_inv]
  rw [hv, Scheme.Modules.Hom.pullback_map_pullbackDualMap_assoc _ f hf,
    ← Scheme.Modules.Hom.pullbackDualMap_comp,
    ← Scheme.Hom.grassmannianUniversalKernelPullbackIso_inv_grassmannianClassifiedKernelι,
    Iso.hom_inv_id_assoc]

/-- The morphism `G(l, E^∨) ⟶ G(k, E)` that sends a quotient of `g^* E^∨` with kernel `L` to the
quotient `g^* E ≅ g^* E^∨∨ ⟶ L^∨`. -/
private def grassmannianDualInv : grassmannian E.dual.obj l ⟶ grassmannian E.obj k :=
  E.dual.grassmannianDualHom (fun x ↦ rank_dual_apply_eq_add (h x)) ≫
    Scheme.Modules.Hom.grassmannianComap (E := E.dual.dual.obj) (doubleDualMap E.obj) k

private theorem grassmannianDualHom_comp_grassmannianDualInv :
    E.grassmannianDualHom h ≫ E.grassmannianDualInv h = 𝟙 _ := by
  let r := (grassmannianUniversalKernelι E.obj k).pullbackDualMap
  have hD : E.grassmannianDualHom h ≫ grassmannianToBase E.dual.obj l =
      grassmannianToBase E.obj k := by
    rw [grassmannianDualHom, Scheme.Modules.Hom.grassmannianClassifyingHom_toBase]
  let j := (grassmannianToBase E.obj k).grassmannianClassifiedKernelι _ hD
  -- the functionals in the kernel classified by `grassmannianDualHom` vanish on the universal
  -- subbundle, because `r` and the quotient by this kernel have the same classifying morphism
  have hj : j ≫ r = 0 := by
    refine (Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_comp_eq_zero
      (Q' := (E.grassmannianUniversalSubbundle k).dual)
      (Scheme.Hom.rank_grassmannianClassifiedQuotient _ _ hD) r
      (fun _ ↦ E.rank_dual_grassmannianClassifiedSubbundle _ _ _ (h _))
      (Scheme.Hom.shortExact_grassmannianClassifiedKernel _ _ hD).exact).1 ?_
    rw [Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ,
      grassmannianDualHom]
  -- so evaluation `π^* E ⟶ L^∨` on that kernel `L` vanishes on the universal subbundle
  have h0 : grassmannianUniversalKernelι E.obj k ≫
      (Scheme.Modules.pullback _).map (doubleDualMap E.obj) ≫ j.pullbackDualMap = 0 := by
    rw [Scheme.Modules.Hom.comp_map_doubleDualMap_comp_pullbackDualMap, hj, pre_app_zero, comp_zero]
  rw [grassmannianDualInv, ← Category.assoc, E.dual.comp_grassmannianDualHom _ _ hD]
  refine (Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianComap (E := E.dual.dual.obj) _
    (Q := (E.dual.grassmannianClassifiedSubbundle _ _ hD).dual) _ _).trans ?_
  rw [← grassmannianClassifyingHom_grassmannianUniversalQuotientπ, eq_comm]
  exact (Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_comp_eq_zero _ _ _
    (shortExact_grassmannianUniversalKernel E.obj k).exact).2 h0

/-- **Duality of relative Grassmannians.** For a finite locally free sheaf `E` of constant rank
`k + l` on `X`, the isomorphism `G(k, E) ≅ G(l, E^∨)` over `X` that sends a rank-`k` quotient of `E`
to the dual of its kernel. -/
def grassmannianDualIso : grassmannian E.obj k ≅ grassmannian E.dual.obj l :=
  have hE := E.grassmannianDualHom_comp_grassmannianDualInv h
  have h' (x : X) : E.dual.rank x = l + k := rank_dual_apply_eq_add (h x)
  -- the inverse is a monomorphism, because `grassmannianDualHom` for `E^∨` has a left inverse
  have : IsSplitMono (E.dual.grassmannianDualHom h') :=
    ⟨⟨_, E.dual.grassmannianDualHom_comp_grassmannianDualInv h'⟩⟩
  have : Mono (E.grassmannianDualInv h) := by
    rw [grassmannianDualInv]
    infer_instance
  { hom := E.grassmannianDualHom h
    inv := E.grassmannianDualInv h
    hom_inv_id := hE
    inv_hom_id := by
      rw [← cancel_mono (E.grassmannianDualInv h), Category.assoc, hE, Category.comp_id,
        Category.id_comp] }

/-- `grassmannianDualHom` is the isomorphism, by definition. -/
private theorem grassmannianDualIso_hom : (E.grassmannianDualIso h).hom = E.grassmannianDualHom h :=
  rfl

/-- The isomorphism `G(k, E) ≅ G(l, E^∨)` is the morphism classifying the restriction of functionals
from the pullback of `E^∨` to the dual of the universal subbundle of `E`. -/
theorem grassmannianDualIso_hom_eq_grassmannianClassifyingHom :
    (E.grassmannianDualIso h).hom =
      (grassmannianUniversalKernelι E.obj k).pullbackDualMap.grassmannianClassifyingHom
        (Q := (E.grassmannianUniversalSubbundle k).dual)
        fun _ ↦ E.rank_dual_grassmannianClassifiedSubbundle _ _ _ (h _) := by
  rw [grassmannianDualIso_hom, grassmannianDualHom]

/-- The inverse of the duality for `E` is the duality for `E^∨` followed by the morphism
`G(k, E^∨∨) ⟶ G(k, E)` induced by `E ≅ E^∨∨`. -/
theorem grassmannianDualIso_inv_eq_hom_comp_grassmannianComap :
    (E.grassmannianDualIso h).inv =
      (E.dual.grassmannianDualIso fun x ↦ rank_dual_apply_eq_add (h x)).hom ≫
        Scheme.Modules.Hom.grassmannianComap (E := E.dual.dual.obj) (doubleDualMap E.obj) k :=
  (rfl)

-- `simp↓`, because `dual_obj` rewrites the subterm `E.dual.obj` of the left side.
/-- `G(k, E) ≅ G(l, E^∨)` is an isomorphism over `X`. -/
@[reassoc (attr := simp↓)]
theorem grassmannianDualIso_hom_toBase :
    (E.grassmannianDualIso h).hom ≫ grassmannianToBase E.dual.obj l =
      grassmannianToBase E.obj k := by
  rw [grassmannianDualIso_hom_eq_grassmannianClassifyingHom]
  exact Scheme.Modules.Hom.grassmannianClassifyingHom_toBase _ _

/-- The inverse of `G(k, E) ≅ G(l, E^∨)` is a morphism over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianDualIso_inv_toBase :
    (E.grassmannianDualIso h).inv ≫ grassmannianToBase E.obj k =
      grassmannianToBase E.dual.obj l := by
  rw [Iso.inv_comp_eq, grassmannianDualIso_hom_toBase]

/-- **Duality on classified subbundles.** Let `f : T ⟶ G(k, E)` be a morphism over `g : T ⟶ X`, and
`K` the subbundle of `g^* E` that it classifies. Then `f` followed by `G(k, E) ≅ G(l, E^∨)`
classifies the restriction of functionals `g^* E^∨ ⟶ K^∨`. -/
theorem comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom (f : T ⟶ grassmannian E.obj k)
    (hf : f ≫ grassmannianToBase E.obj k = g) :
    f ≫ (E.grassmannianDualIso h).hom =
      (g.grassmannianClassifiedKernelι f hf).pullbackDualMap.grassmannianClassifyingHom
        (Q := (E.grassmannianClassifiedSubbundle g f hf).dual)
        fun x ↦ E.rank_dual_grassmannianClassifiedSubbundle g f hf (h (g x)) := by
  rw [grassmannianDualIso_hom, E.comp_grassmannianDualHom h f hf]

/-- Let `f : T ⟶ G(l, E^∨)` be a morphism over `g : T ⟶ X`, and `L` the subbundle of `g^* E^∨` that
it classifies. Then `f` followed by the inverse of `G(k, E) ≅ G(l, E^∨)` classifies
`g^* E ≅ g^* E^∨∨ ⟶ L^∨`, which evaluates the functionals in `L`. -/
theorem comp_grassmannianDualIso_inv_eq_grassmannianClassifyingHom
    (f : T ⟶ grassmannian E.dual.obj l) (hf : f ≫ grassmannianToBase E.dual.obj l = g) :
    f ≫ (E.grassmannianDualIso h).inv =
      ((Scheme.Modules.pullback g).map (doubleDualMap E.obj) ≫
        (g.grassmannianClassifiedKernelι f hf).pullbackDualMap).grassmannianClassifyingHom
          (Q := (E.dual.grassmannianClassifiedSubbundle g f hf).dual)
          fun x ↦ E.dual.rank_dual_grassmannianClassifiedSubbundle g f hf
            (rank_dual_apply_eq_add (h (g x))) := by
  rw [grassmannianDualIso_inv_eq_hom_comp_grassmannianComap, ← Category.assoc,
    E.dual.comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom _ _ hf]
  exact Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianComap (E := E.dual.dual.obj) _
    (Q := (E.dual.grassmannianClassifiedSubbundle g f hf).dual) _ _

/-- **Duality on points.** Let `0 → K → g^* E → Q → 0` be a short exact sequence of finite locally
free sheaves on `T` with `Q` of rank `k`. The isomorphism `G(k, E) ≅ G(l, E^∨)` sends the morphism
classifying `g^* E ⟶ Q` to the morphism classifying `g^* E^∨ ⟶ K^∨`. -/
theorem grassmannianClassifyingHom_comp_grassmannianDualIso_hom {K Q : FiniteLocallyFreeSheaf T}
    {i : K.obj ⟶ (Scheme.Modules.pullback g).obj E.obj}
    {q : (Scheme.Modules.pullback g).obj E.obj ⟶ Q.obj} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) (hk : ∀ x, Q.rank x = k) :
    haveI : Epi q := hS.epi_g
    haveI := hS.epi_pullbackDualMap E.property Q.property
    q.grassmannianClassifyingHom hk ≫ (E.grassmannianDualIso h).hom =
      i.pullbackDualMap.grassmannianClassifyingHom (Q := K.dual)
        fun x ↦ rank_dual_apply_of_shortExact_pullback hS (h (g x)) (hk x) := by
  have : Epi q := hS.epi_g
  have := hS.epi_pullbackDualMap E.property Q.property
  have hf := q.grassmannianClassifyingHom_toBase hk
  -- the kernel classified by the morphism of `q` is `K`
  obtain ⟨e, he⟩ :=
    (Scheme.Modules.Hom.eq_grassmannianClassifyingHom_iff_exists_iso hk hS _ hf).1 rfl
  rw [E.comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom h _ hf]
  exact (Scheme.Modules.Hom.grassmannianClassifyingHom_eq_of_comp_eq (Q := K.dual)
    (Q' := (E.grassmannianClassifiedSubbundle g _ hf).dual) _ _ _ _
    ((pre e.hom).app (𝟙_ T.Modules)) (by rw [← Scheme.Modules.Hom.pullbackDualMap_comp, he])).symm

/-- Let `0 → L → g^* E^∨ → P → 0` be a short exact sequence of finite locally free sheaves on `T`
with `P` of rank `l`. The inverse of `G(k, E) ≅ G(l, E^∨)` sends the morphism classifying
`g^* E^∨ ⟶ P` to the morphism classifying `g^* E ≅ g^* E^∨∨ ⟶ L^∨`. -/
theorem grassmannianClassifyingHom_comp_grassmannianDualIso_inv {L P : FiniteLocallyFreeSheaf T}
    {j : L.obj ⟶ (Scheme.Modules.pullback g).obj E.dual.obj}
    {p : (Scheme.Modules.pullback g).obj E.dual.obj ⟶ P.obj} {w : j ≫ p = 0}
    (hS : (ShortComplex.mk j p w).ShortExact) (hl : ∀ x, P.rank x = l) :
    haveI : Epi p := hS.epi_g
    haveI := hS.epi_pullbackDualMap E.dual.property P.property
    p.grassmannianClassifyingHom hl ≫ (E.grassmannianDualIso h).inv =
      ((Scheme.Modules.pullback g).map (doubleDualMap E.obj) ≫
        j.pullbackDualMap).grassmannianClassifyingHom (Q := L.dual)
          fun x ↦ rank_dual_apply_of_shortExact_pullback hS (rank_dual_apply_eq_add (h (g x)))
            (hl x) := by
  have : Epi p := hS.epi_g
  have := hS.epi_pullbackDualMap E.dual.property P.property
  rw [grassmannianDualIso_inv_eq_hom_comp_grassmannianComap, ← Category.assoc,
    E.dual.grassmannianClassifyingHom_comp_grassmannianDualIso_hom _ hS hl]
  exact Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianComap (E := E.dual.dual.obj) _
    (Q := L.dual) _ _

/-- **The universal quotient under duality.** The pullback along `G(k, E) ≅ G(l, E^∨)` of the
universal quotient of `E^∨` is the dual of the universal subbundle of `E`, compatibly with the maps
from the pullback of `E^∨`
(`pullback_map_grassmannianUniversalQuotientπ_grassmannianDualIsoHomUniversalQuotientIso_hom`). -/
def grassmannianDualIsoHomUniversalQuotientIso :
    (Scheme.Modules.pullback (E.grassmannianDualIso h).hom).obj
        (grassmannianUniversalQuotient E.dual.obj l).obj ≅
      (E.grassmannianUniversalSubbundle k).dual.obj :=
  Scheme.Modules.Hom.pullbackGrassmannianUniversalQuotientIsoOfEq
    (Q := (E.grassmannianUniversalSubbundle k).dual) _ _
    (E.grassmannianDualIso_hom_eq_grassmannianClassifyingHom h)

-- `simp↓`, because `dual_obj` would first rewrite `E.dual.obj` inside the left side.
/-- Under the isomorphism of the pulled-back universal quotient of `E^∨` with the dual of the
universal subbundle of `E`, the pullback of the universal projection is restriction of
functionals. -/
@[reassoc (attr := simp↓)]
theorem pullback_map_grassmannianUniversalQuotientπ_grassmannianDualIsoHomUniversalQuotientIso_hom :
    (Scheme.Modules.pullbackCongr (E.grassmannianDualIso_hom_toBase h).symm).hom.app E.dual.obj ≫
      (Scheme.Modules.pullbackComp (E.grassmannianDualIso h).hom
        (grassmannianToBase E.dual.obj l)).inv.app E.dual.obj ≫
        (Scheme.Modules.pullback (E.grassmannianDualIso h).hom).map
          (grassmannianUniversalQuotientπ E.dual.obj l) ≫
          (E.grassmannianDualIsoHomUniversalQuotientIso h).hom =
      (grassmannianUniversalKernelι E.obj k).pullbackDualMap :=
  Hom.pullback_map_grassmannianUniversalQuotientπ_pullbackGrassmannianUniversalQuotientIsoOfEq_hom
    (Q := (E.grassmannianUniversalSubbundle k).dual) _ _ _

/-- The pullback along `G(l, E^∨) ≅ G(k, E)` of the universal quotient of `E` is the dual of the
universal subbundle of `E^∨`, compatibly with the maps from the pullback of `E`
(`pullback_map_grassmannianUniversalQuotientπ_grassmannianDualIsoInvUniversalQuotientIso_hom`). -/
def grassmannianDualIsoInvUniversalQuotientIso :
    (Scheme.Modules.pullback (E.grassmannianDualIso h).inv).obj
        (grassmannianUniversalQuotient E.obj k).obj ≅
      (E.dual.grassmannianUniversalSubbundle l).dual.obj :=
  Scheme.Modules.Hom.pullbackGrassmannianUniversalQuotientIsoOfEq
    (Q := (E.dual.grassmannianUniversalSubbundle l).dual) _ _ ((Category.id_comp _).symm.trans
      (E.comp_grassmannianDualIso_inv_eq_grassmannianClassifyingHom h (𝟙 _) (Category.id_comp _)))

-- `simp↓`, because `dual_obj` would first rewrite `E.dual.obj` inside the left side.
/-- Under the isomorphism of the pulled-back universal quotient of `E` with the dual of the
universal subbundle of `E^∨`, the pullback of the universal projection is `E ≅ E^∨∨` followed by
restriction of functionals on `E^∨`. -/
@[reassoc (attr := simp↓)]
theorem pullback_map_grassmannianUniversalQuotientπ_grassmannianDualIsoInvUniversalQuotientIso_hom :
    (Scheme.Modules.pullbackCongr (E.grassmannianDualIso_inv_toBase h).symm).hom.app E.obj ≫
      (Scheme.Modules.pullbackComp (E.grassmannianDualIso h).inv
        (grassmannianToBase E.obj k)).inv.app E.obj ≫
        (Scheme.Modules.pullback (E.grassmannianDualIso h).inv).map
          (grassmannianUniversalQuotientπ E.obj k) ≫
          (E.grassmannianDualIsoInvUniversalQuotientIso h).hom =
      (Scheme.Modules.pullback (grassmannianToBase E.dual.obj l)).map (doubleDualMap E.obj) ≫
        (grassmannianUniversalKernelι E.dual.obj l).pullbackDualMap :=
  Hom.pullback_map_grassmannianUniversalQuotientπ_pullbackGrassmannianUniversalQuotientIsoOfEq_hom
    (Q := (E.dual.grassmannianUniversalSubbundle l).dual) _ _ _

end Hom

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
