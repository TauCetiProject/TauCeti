/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.MaximalCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Product
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The adelic compact subgroups of `GL ι` attached to a finite level

Let `K` be a field with infinite adeles `K_∞ = ∏_{v | ∞} K_v`. The **standard maximal compact
subgroup** `K_∞ⁱ` of `GL ι (K_∞)` (`NumberField.InfiniteAdeleRing.maxCompact K ι`) is the
product over the infinite places of the standard maximal compact subgroups
`NumberField.InfinitePlace.maxCompact`, the orthogonal group `O(n)` at a real place and the
unitary group `U(n)` at a complex place. Equivalently, an invertible matrix over `K_∞` lies in it
exactly when its image in `GL ι ℂ` at every infinite place is unitary
(`NumberField.InfiniteAdeleRing.mem_maxCompact_iff_infiniteAdeleToComplex`). It is a
maximal compact subgroup of `GL ι (K_∞)`
(`NumberField.InfiniteAdeleRing.maximal_isCompact_maxCompact`), being a product of maximal compact
subgroups (`Subgroup.maximal_isCompact_pi`); in particular it is compact
(`NumberField.InfiniteAdeleRing.isCompact_maxCompact`).

For a Dedekind domain `R` with fraction field `K` and a subgroup `U` of `GL ι (𝔸_{K,f})`, the
adelic subgroup `K_∞ⁱ × U` of `GL ι (𝔸_K)`, `𝔸_K = K_∞ × 𝔸_{K,f}`, is
`NumberField.AdeleRing.maxCompactProd R K ι U`; it is isomorphic to `K_∞ⁱ × U`
(`NumberField.AdeleRing.maxCompactProdEquiv`) and compact when `U` is
(`NumberField.AdeleRing.isCompact_maxCompactProd`). For `GL₂` and the mixed `K₀`/`K₁` level
`IsDedekindDomain.FiniteAdeleRing.mixedLevel` of a choice of depths and of `K₀` or `K₁` at each
finite place, this is the full adelic compact subgroup of that level, with `O(2)` at the real places
and `U(2)` at the complex places; it is compact when the residue fields are finite
(`NumberField.AdeleRing.isCompact_maxCompactProd_mixedLevel`).

## Main definitions

* `NumberField.InfiniteAdeleRing.maxCompact K ι`: the product of the standard maximal compact
  subgroups of `GL ι (K_v)` over the infinite places.
* `NumberField.AdeleRing.maxCompactProd R K ι U`: the subgroup `K_∞ⁱ × U` of `GL ι (𝔸_K)`.
* `NumberField.AdeleRing.maxCompactProdEquiv`: its isomorphism with `K_∞ⁱ × U`.

## Main results

* `NumberField.InfiniteAdeleRing.mem_maxCompact_iff`,
  `NumberField.InfiniteAdeleRing.mem_maxCompact_iff_infiniteAdeleToComplex`: membership place
  by place.
* `NumberField.InfiniteAdeleRing.isCompact_maxCompact`: `K_∞ⁱ` is compact.
* `NumberField.InfiniteAdeleRing.maximal_isCompact_maxCompact`: `K_∞ⁱ` is a maximal compact
  subgroup of `GL ι (K_∞)`.
* `NumberField.AdeleRing.mem_maxCompactProd_iff`: membership through the two components.
* `NumberField.AdeleRing.isCompact_maxCompactProd`: `K_∞ⁱ × U` is compact for compact `U`.
* `NumberField.AdeleRing.isCompact_maxCompactProd_mixedLevel`: the full adelic compact subgroup
  of a mixed `K₀`/`K₁` level of `GL₂` is compact.

## References

* H. Jacquet and R. P. Langlands, *Automorphic forms on `GL(2)`*, Lecture Notes in Math. 114
  (1970), §2, p. 12, for the compact subgroups at the archimedean and finite places.
-/

public section

noncomputable section

open Matrix Topology IsDedekindDomain

namespace NumberField

namespace InfiniteAdeleRing

variable (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The **standard maximal compact subgroup** of `GL ι (K_∞)`: the invertible matrices over the
infinite adeles whose component at every infinite place `v` lies in the standard maximal compact
subgroup `NumberField.InfinitePlace.maxCompact` of `GL ι (K_v)`, that is in `O(n)` at a real
place and in `U(n)` at a complex place. -/
def maxCompact : Subgroup (GL ι (InfiniteAdeleRing K)) :=
  ⨅ v : InfinitePlace K, (v.maxCompact ι).comap
    (GeneralLinearGroup.map (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v))

variable {K ι}

/-- An invertible matrix over `K_∞` lies in the standard maximal compact subgroup exactly when its
component at every infinite place lies in the standard maximal compact subgroup there. -/
@[simp]
theorem mem_maxCompact_iff {g : GL ι (InfiniteAdeleRing K)} :
    g ∈ maxCompact K ι ↔ ∀ v : InfinitePlace K,
      GeneralLinearGroup.map (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v) g ∈
        v.maxCompact ι :=
  Subgroup.mem_iInf

/-- An invertible matrix over `K_∞` lies in the standard maximal compact subgroup exactly when its
image in `GL ι ℂ` at every infinite place is unitary. -/
theorem mem_maxCompact_iff_infiniteAdeleToComplex {g : GL ι (InfiniteAdeleRing K)} :
    g ∈ maxCompact K ι ↔ ∀ v : InfinitePlace K,
      GeneralLinearGroup.map (TauCeti.infiniteAdeleToComplex K v) g ∈ unitarySubgroup (GL ι ℂ) := by
  have h (v : InfinitePlace K) : TauCeti.infiniteAdeleToComplex K v =
      (InfinitePlace.Completion.extensionEmbedding v).comp
        (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v) :=
    RingHom.ext fun a ↦ TauCeti.infiniteAdeleToComplex_apply v a
  simp only [mem_maxCompact_iff, InfinitePlace.mem_maxCompact_iff, h,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- **The standard maximal compact subgroup of `GL ι (K_∞)` is a maximal compact subgroup**: it is
compact, and no strictly larger subgroup of `GL ι (K_∞)` is. Here `K` may be any field. -/
theorem maximal_isCompact_maxCompact :
    Maximal (fun H : Subgroup (GL ι (InfiniteAdeleRing K)) ↦
      IsCompact (H : Set (GL ι (InfiniteAdeleRing K)))) (maxCompact K ι) := by
  -- Under `piEquiv` the subgroup is the product of the local factors.
  let e : GL ι (InfiniteAdeleRing K) ≃* ∀ v : InfinitePlace K, GL ι v.Completion :=
    GeneralLinearGroup.piEquiv fun v : InfinitePlace K ↦ v.Completion
  have he (g : GL ι (InfiniteAdeleRing K)) (v : InfinitePlace K) : e g v =
      GeneralLinearGroup.map (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v) g :=
    GeneralLinearGroup.piEquiv_apply_eq_map_eval _ g v
  have hpi := Subgroup.maximal_isCompact_pi fun v : InfinitePlace K ↦
    InfinitePlace.maximal_isCompact_maxCompact (v := v) (ι := ι)
  have h : maxCompact K ι =
      (Subgroup.pi Set.univ fun v : InfinitePlace K ↦ v.maxCompact ι).comap e.toMonoidHom := by
    ext g
    simp only [mem_maxCompact_iff, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ,
      true_imp_iff, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, he]
  rw [h]
  refine Subgroup.maximal_isCompact_comap (GeneralLinearGroup.continuous_piEquiv _) e.surjective
    hpi ?_
  rw [Subgroup.coe_comap, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← MulEquiv.coe_toEquiv, ← Equiv.image_symm_eq_preimage]
  exact hpi.1.image (GeneralLinearGroup.continuous_piEquiv_symm _)

/-- The standard maximal compact subgroup of `GL ι (K_∞)` is compact; `K` may be any field. -/
theorem isCompact_maxCompact :
    IsCompact (maxCompact K ι : Set (GL ι (InfiniteAdeleRing K))) :=
  maximal_isCompact_maxCompact.1

end InfiniteAdeleRing

namespace AdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The splitting `GL ι (𝔸_K) ≃* GL ι (K_∞) × GL ι (𝔸_{K,f})` of an invertible adelic matrix into
its infinite and finite components. -/
private abbrev splitGL :
    GL ι (AdeleRing R K) ≃* GL ι (InfiniteAdeleRing K) × GL ι (FiniteAdeleRing R K) :=
  GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)

variable {R K ι} in
private theorem splitGL_apply (g : GL ι (AdeleRing R K)) :
    splitGL R K ι g =
      (GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K)) g,
        GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K)) g) :=
  GeneralLinearGroup.prodEquiv_apply _ _ _ g

/-- The **adelic compact subgroup `K_∞ⁱ × U`** of `GL ι (𝔸_K)` attached to a subgroup `U` of
`GL ι (𝔸_{K,f})`: the invertible adelic matrices whose infinite component lies in the standard
maximal compact subgroup `NumberField.InfiniteAdeleRing.maxCompact` of `GL ι (K_∞)` and whose
finite component lies in `U`. For a compact open level `U` this is the full adelic compact subgroup
of level `U`. -/
def maxCompactProd (U : Subgroup (GL ι (FiniteAdeleRing R K))) :
    Subgroup (GL ι (AdeleRing R K)) :=
  ((InfiniteAdeleRing.maxCompact K ι).prod U).comap (splitGL R K ι).toMonoidHom

variable {R K ι}

/-- An invertible adelic matrix lies in `K_∞ⁱ × U` exactly when its infinite component lies in the
standard maximal compact subgroup and its finite component lies in `U`. -/
@[simp]
theorem mem_maxCompactProd_iff {U : Subgroup (GL ι (FiniteAdeleRing R K))}
    {g : GL ι (AdeleRing R K)} :
    g ∈ maxCompactProd R K ι U ↔
      GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K)) g ∈
          InfiniteAdeleRing.maxCompact K ι ∧
        GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K)) g ∈ U := by
  rw [maxCompactProd, Subgroup.mem_comap, Subgroup.mem_prod, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, splitGL_apply]

/-- Enlarging the finite level enlarges the adelic compact subgroup. -/
theorem maxCompactProd_mono {U U' : Subgroup (GL ι (FiniteAdeleRing R K))} (h : U ≤ U') :
    maxCompactProd R K ι U ≤ maxCompactProd R K ι U' :=
  Subgroup.comap_mono (Subgroup.prod_mono le_rfl h)

/-- The splitting of `GL ι (𝔸_K)` carries `K_∞ⁱ × U` onto the product subgroup. -/
private theorem map_splitGL_maxCompactProd (U : Subgroup (GL ι (FiniteAdeleRing R K))) :
    (maxCompactProd R K ι U).map (splitGL R K ι : _ →* _) =
      (InfiniteAdeleRing.maxCompact K ι).prod U := by
  rw [maxCompactProd, MulEquiv.toMonoidHom_eq_coe]
  exact Subgroup.map_comap_eq_self_of_surjective (splitGL R K ι).surjective _

variable (R K ι) in
/-- The adelic compact subgroup `K_∞ⁱ × U` is isomorphic to the product of the standard maximal
compact subgroup of `GL ι (K_∞)` and `U`, by taking the infinite and finite components. -/
def maxCompactProdEquiv (U : Subgroup (GL ι (FiniteAdeleRing R K))) :
    maxCompactProd R K ι U ≃* InfiniteAdeleRing.maxCompact K ι × U :=
  ((splitGL R K ι).subgroupMap (maxCompactProd R K ι U)).trans <|
    (MulEquiv.subgroupCongr (map_splitGL_maxCompactProd U)).trans (Subgroup.prodEquiv _ _)

@[simp]
theorem coe_maxCompactProdEquiv_apply_fst (U : Subgroup (GL ι (FiniteAdeleRing R K)))
    (g : maxCompactProd R K ι U) :
    ((maxCompactProdEquiv R K ι U g).1 : GL ι (InfiniteAdeleRing K)) =
      GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))
        (g : GL ι (AdeleRing R K)) := by
  simp only [maxCompactProdEquiv, MulEquiv.trans_apply, Subgroup.prodEquiv_apply_fst,
    MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply, splitGL_apply]

@[simp]
theorem coe_maxCompactProdEquiv_apply_snd (U : Subgroup (GL ι (FiniteAdeleRing R K)))
    (g : maxCompactProd R K ι U) :
    ((maxCompactProdEquiv R K ι U g).2 : GL ι (FiniteAdeleRing R K)) =
      GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))
        (g : GL ι (AdeleRing R K)) := by
  simp only [maxCompactProdEquiv, MulEquiv.trans_apply, Subgroup.prodEquiv_apply_snd,
    MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply, splitGL_apply]

/-- The infinite component of the matrix assembled by the inverse of
`NumberField.AdeleRing.maxCompactProdEquiv` is the first entry of the pair. -/
@[simp]
theorem map_fst_maxCompactProdEquiv_symm (U : Subgroup (GL ι (FiniteAdeleRing R K)))
    (p : InfiniteAdeleRing.maxCompact K ι × U) :
    GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))
        ((maxCompactProdEquiv R K ι U).symm p : GL ι (AdeleRing R K)) = p.1 := by
  rw [← coe_maxCompactProdEquiv_apply_fst, MulEquiv.apply_symm_apply]

/-- The finite component of the matrix assembled by the inverse of
`NumberField.AdeleRing.maxCompactProdEquiv` is the second entry of the pair. -/
@[simp]
theorem map_snd_maxCompactProdEquiv_symm (U : Subgroup (GL ι (FiniteAdeleRing R K)))
    (p : InfiniteAdeleRing.maxCompact K ι × U) :
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))
        ((maxCompactProdEquiv R K ι U).symm p : GL ι (AdeleRing R K)) = p.2 := by
  rw [← coe_maxCompactProdEquiv_apply_snd, MulEquiv.apply_symm_apply]

/-- **The adelic compact subgroup `K_∞ⁱ × U` of `GL ι (𝔸_K)` is compact** when `U` is compact in
`GL ι (𝔸_{K,f})`. -/
theorem isCompact_maxCompactProd {U : Subgroup (GL ι (FiniteAdeleRing R K))}
    (hU : IsCompact (U : Set (GL ι (FiniteAdeleRing R K)))) :
    IsCompact (maxCompactProd R K ι U : Set (GL ι (AdeleRing R K))) := by
  have h : (maxCompactProd R K ι U : Set (GL ι (AdeleRing R K))) =
      (splitGL R K ι).symm '' ((InfiniteAdeleRing.maxCompact K ι : Set _) ×ˢ (U : Set _)) := by
    rw [maxCompactProd, Subgroup.coe_comap, Subgroup.coe_prod, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    exact ((splitGL R K ι).toEquiv.image_symm_eq_preimage _).symm
  rw [h]
  exact (InfiniteAdeleRing.isCompact_maxCompact.prod hU).image
    GeneralLinearGroup.continuous_prodEquiv_symm

/-! ### The full adelic compact subgroup of a mixed `K₀`/`K₁` level of `GL₂` -/

/-- **The full adelic compact subgroup of a mixed `K₀`/`K₁` level of `GL₂` is compact**: `O(2)` at
the real places, `U(2)` at the complex places, and at each finite place `v` the level `K₁(𝔭_vⁿᵛ)`
if `v ∈ T` and `K₀(𝔭_vⁿᵛ)` otherwise, when the residue fields of `R` are finite. -/
theorem isCompact_maxCompactProd_mixedLevel [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    IsCompact (maxCompactProd R K (Fin 2) (FiniteAdeleRing.mixedLevel K n T) :
      Set (GL (Fin 2) (AdeleRing R K))) :=
  isCompact_maxCompactProd (FiniteAdeleRing.isCompact_mixedLevel K n T)

end AdeleRing

end NumberField
