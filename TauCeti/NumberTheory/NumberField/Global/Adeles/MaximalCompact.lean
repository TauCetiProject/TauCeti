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
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The adelic compact subgroups of `GL ι` attached to a finite level

Let `K` be a field with infinite adeles `K_∞ = ∏_{v | ∞} K_v`. The **standard maximal compact
subgroup** `K_∞ⁱ` of `GL ι (K_∞)` (`NumberField.InfiniteAdeleRing.maximalCompact K ι`) is the
product over the infinite places of the standard maximal compact subgroups
`NumberField.InfinitePlace.maximalCompact`, the orthogonal group `O(n)` at a real place and the
unitary group `U(n)` at a complex place. Equivalently, an invertible matrix over `K_∞` lies in it
exactly when its image in `GL ι ℂ` at every infinite place is unitary
(`NumberField.InfiniteAdeleRing.mem_maximalCompact_iff_infiniteAdeleToComplex`). It is compact,
because the entries of a unitary matrix have absolute value at most one
(`NumberField.InfiniteAdeleRing.isCompact_maximalCompact`), and it is a maximal compact subgroup
of `GL ι (K_∞)` (`NumberField.InfiniteAdeleRing.maximal_isCompact_maximalCompact`): the image at
each place of a compact subgroup containing it is a compact subgroup containing the local factor,
hence equal to it.

For a Dedekind domain `R` with fraction field `K` and a subgroup `U` of `GL ι (𝔸_{K,f})`, the
adelic subgroup `K_∞ⁱ × U` of `GL ι (𝔸_K)`, `𝔸_K = K_∞ × 𝔸_{K,f}`, is
`NumberField.AdeleRing.maximalCompactProd R K ι U`; it is isomorphic to `K_∞ⁱ × U`
(`NumberField.AdeleRing.maximalCompactProdEquiv`) and compact when `U` is
(`NumberField.AdeleRing.isCompact_maximalCompactProd`). For `GL₂` and the mixed `K₀`/`K₁` level
`IsDedekindDomain.FiniteAdeleRing.mixedLevel` of a choice of depths and of `K₀` or `K₁` at each
finite place, this is the full adelic compact subgroup of that level, with `O(2)` at the real places
and `U(2)` at the complex places; it is compact when the residue fields are finite
(`NumberField.AdeleRing.isCompact_maximalCompactProd_mixedLevel`).

## Main definitions

* `NumberField.InfiniteAdeleRing.maximalCompact K ι`: the product of the standard maximal compact
  subgroups of `GL ι (K_v)` over the infinite places.
* `NumberField.AdeleRing.maximalCompactProd R K ι U`: the subgroup `K_∞ⁱ × U` of `GL ι (𝔸_K)`.
* `NumberField.AdeleRing.maximalCompactProdEquiv`: its isomorphism with `K_∞ⁱ × U`.

## Main results

* `NumberField.InfiniteAdeleRing.mem_maximalCompact_iff`,
  `NumberField.InfiniteAdeleRing.mem_maximalCompact_iff_infiniteAdeleToComplex`: membership place
  by place.
* `NumberField.InfiniteAdeleRing.isCompact_maximalCompact`: `K_∞ⁱ` is compact.
* `NumberField.InfiniteAdeleRing.maximal_isCompact_maximalCompact`: `K_∞ⁱ` is a maximal compact
  subgroup of `GL ι (K_∞)`.
* `NumberField.AdeleRing.mem_maximalCompactProd_iff`: membership through the two components.
* `NumberField.AdeleRing.isCompact_maximalCompactProd`: `K_∞ⁱ × U` is compact for compact `U`.
* `NumberField.AdeleRing.isCompact_maximalCompactProd_mixedLevel`: the full adelic compact subgroup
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
subgroup `NumberField.InfinitePlace.maximalCompact` of `GL ι (K_v)`, that is in `O(n)` at a real
place and in `U(n)` at a complex place. -/
def maximalCompact : Subgroup (GL ι (InfiniteAdeleRing K)) :=
  ⨅ v : InfinitePlace K, (v.maximalCompact ι).comap
    (GeneralLinearGroup.map (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v))

variable {K ι}

/-- An invertible matrix over `K_∞` lies in the standard maximal compact subgroup exactly when its
component at every infinite place lies in the standard maximal compact subgroup there. -/
@[simp]
theorem mem_maximalCompact_iff {g : GL ι (InfiniteAdeleRing K)} :
    g ∈ maximalCompact K ι ↔ ∀ v : InfinitePlace K,
      GeneralLinearGroup.map (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v) g ∈
        v.maximalCompact ι :=
  Subgroup.mem_iInf

/-- An invertible matrix over `K_∞` lies in the standard maximal compact subgroup exactly when its
image in `GL ι ℂ` at every infinite place is unitary. -/
theorem mem_maximalCompact_iff_infiniteAdeleToComplex {g : GL ι (InfiniteAdeleRing K)} :
    g ∈ maximalCompact K ι ↔ ∀ v : InfinitePlace K,
      GeneralLinearGroup.map (TauCeti.infiniteAdeleToComplex K v) g ∈ unitarySubgroup (GL ι ℂ) := by
  have h (v : InfinitePlace K) : TauCeti.infiniteAdeleToComplex K v =
      (InfinitePlace.Completion.extensionEmbedding v).comp
        (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v) :=
    RingHom.ext fun a ↦ TauCeti.infiniteAdeleToComplex_apply v a
  simp only [mem_maximalCompact_iff, InfinitePlace.mem_maximalCompact_iff, h,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- **The standard maximal compact subgroup of `GL ι (K_∞)` is compact.** Its underlying matrices
form a closed submonoid of the matrices whose entries have absolute value at most one at every
infinite place, since the entries of a unitary complex matrix do; that set is compact, and the
subgroup is the group of units of this submonoid. -/
theorem isCompact_maximalCompact :
    IsCompact (maximalCompact K ι : Set (GL ι (InfiniteAdeleRing K))) := by
  let S : Submonoid (Matrix ι ι (InfiniteAdeleRing K)) := ⨅ v : InfinitePlace K,
    (unitary (Matrix ι ι ℂ)).comap (TauCeti.infiniteAdeleToComplex K v).mapMatrix.toMonoidHom
  have hmem {M : Matrix ι ι (InfiniteAdeleRing K)} :
      M ∈ S ↔ ∀ v, M.map (TauCeti.infiniteAdeleToComplex K v) ∈ unitary (Matrix ι ι ℂ) :=
    Submonoid.mem_iInf
  have hS : IsCompact (S : Set (Matrix ι ι (InfiniteAdeleRing K))) := by
    refine (TauCeti.isCompact_univ_pi_closedBall K 1).matrix.of_isClosed_subset ?_ ?_
    · have h : (S : Set (Matrix ι ι (InfiniteAdeleRing K))) = ⋂ v : InfinitePlace K,
          (fun M ↦ M.map (TauCeti.infiniteAdeleToComplex K v)) ⁻¹' unitary (Matrix ι ι ℂ) :=
        Set.ext fun _ ↦ by simp only [SetLike.mem_coe, hmem, Set.mem_iInter, Set.mem_preimage]
      rw [h]
      exact isClosed_iInter fun v ↦ isClosed_unitary.preimage
        (continuous_id.matrix_map (TauCeti.continuous_infiniteAdeleToComplex v))
    · intro M hM i j v _
      rw [Metric.mem_closedBall, dist_zero_right,
        ← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
          (map_zero _)]
      simpa only [Matrix.map_apply, TauCeti.infiniteAdeleToComplex_apply] using
        entry_norm_bound_of_unitary (hmem.1 hM v) i j
  have hiff (h : GL ι (InfiniteAdeleRing K)) : (h : Matrix ι ι (InfiniteAdeleRing K)) ∈ S ↔
      h ∈ maximalCompact K ι := by
    simp only [hmem, mem_maximalCompact_iff_infiniteAdeleToComplex,
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, GeneralLinearGroup.val_map_apply]
  have hset : (maximalCompact K ι : Set (GL ι (InfiniteAdeleRing K))) = S.units := by
    ext g
    rw [SetLike.mem_coe, SetLike.mem_coe, Submonoid.mem_units_iff, hiff, hiff, inv_mem_iff,
      and_self]
  rw [hset]
  exact Submonoid.units_isCompact hS

/-- **The standard maximal compact subgroup of `GL ι (K_∞)` is a maximal compact subgroup.** If a
compact subgroup `L` contains it, then its image in `GL ι (K_v)` is a compact subgroup containing
the local factor at `v` (whose elements are the components of elements of `K_∞ⁱ` trivial away from
`v`), hence equal to it by maximality of the local factor; so every element of `L` has all its
components in the local factors. -/
theorem maximal_isCompact_maximalCompact :
    Maximal (fun H : Subgroup (GL ι (InfiniteAdeleRing K)) ↦
      IsCompact (H : Set (GL ι (InfiniteAdeleRing K)))) (maximalCompact K ι) := by
  refine ⟨isCompact_maximalCompact, fun L hL hle g hg ↦ mem_maximalCompact_iff.2 fun v ↦ ?_⟩
  let p := GeneralLinearGroup.map (n := ι)
    (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) v)
  have hp : Continuous p := Continuous.generalLinearGroup_map (continuous_apply v)
  refine InfinitePlace.maximal_isCompact_maximalCompact.2 (y := L.map p)
    (Subgroup.isCompact_map hL p hp) (fun k hk ↦ ?_) ⟨g, hg, rfl⟩
  classical
  let x := (GeneralLinearGroup.piEquiv (fun v : InfinitePlace K ↦ v.Completion)).symm
    (Pi.mulSingle v k)
  refine ⟨x, hle (mem_maximalCompact_iff.2 fun w ↦ ?_), ?_⟩
  · rw [GeneralLinearGroup.map_evalRingHom_piEquiv_symm]
    rcases eq_or_ne w v with rfl | hw
    · rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hw]
      exact (w.maximalCompact ι).one_mem
  · simp only [p, x, GeneralLinearGroup.map_evalRingHom_piEquiv_symm, Pi.mulSingle_eq_same]

end InfiniteAdeleRing

namespace AdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The splitting `GL ι (𝔸_K) ≃* GL ι (K_∞) × GL ι (𝔸_{K,f})` of an invertible adelic matrix into
its infinite and finite components. -/
private abbrev splitGL :
    GL ι (AdeleRing R K) ≃* GL ι (InfiniteAdeleRing K) × GL ι (FiniteAdeleRing R K) :=
  GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)

/-- The **adelic compact subgroup `K_∞ⁱ × U`** of `GL ι (𝔸_K)` attached to a subgroup `U` of
`GL ι (𝔸_{K,f})`: the invertible adelic matrices whose infinite component lies in the standard
maximal compact subgroup `NumberField.InfiniteAdeleRing.maximalCompact` of `GL ι (K_∞)` and whose
finite component lies in `U`. For a compact open level `U` this is the full adelic compact subgroup
of level `U`. -/
def maximalCompactProd (U : Subgroup (GL ι (FiniteAdeleRing R K))) :
    Subgroup (GL ι (AdeleRing R K)) :=
  ((InfiniteAdeleRing.maximalCompact K ι).prod U).comap (splitGL R K ι).toMonoidHom

variable {R K ι}

/-- An invertible adelic matrix lies in `K_∞ⁱ × U` exactly when its infinite component lies in the
standard maximal compact subgroup and its finite component lies in `U`. -/
@[simp]
theorem mem_maximalCompactProd_iff {U : Subgroup (GL ι (FiniteAdeleRing R K))}
    {g : GL ι (AdeleRing R K)} :
    g ∈ maximalCompactProd R K ι U ↔
      GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K)) g ∈
          InfiniteAdeleRing.maximalCompact K ι ∧
        GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K)) g ∈ U :=
  Iff.rfl

/-- Enlarging the finite level enlarges the adelic compact subgroup. -/
theorem maximalCompactProd_mono {U U' : Subgroup (GL ι (FiniteAdeleRing R K))} (h : U ≤ U') :
    maximalCompactProd R K ι U ≤ maximalCompactProd R K ι U' :=
  fun _ hg ↦ ⟨hg.1, h hg.2⟩

variable (R K ι) in
/-- The adelic compact subgroup `K_∞ⁱ × U` is isomorphic to the product of the standard maximal
compact subgroup of `GL ι (K_∞)` and `U`, by taking the infinite and finite components. -/
def maximalCompactProdEquiv (U : Subgroup (GL ι (FiniteAdeleRing R K))) :
    maximalCompactProd R K ι U ≃* InfiniteAdeleRing.maximalCompact K ι × U :=
  ((splitGL R K ι).subgroupMap (maximalCompactProd R K ι U)).trans <|
    (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective
      (splitGL R K ι).surjective _)).trans (Subgroup.prodEquiv _ _)

@[simp]
theorem coe_maximalCompactProdEquiv_apply_fst (U : Subgroup (GL ι (FiniteAdeleRing R K)))
    (g : maximalCompactProd R K ι U) :
    ((maximalCompactProdEquiv R K ι U g).1 : GL ι (InfiniteAdeleRing K)) =
      GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))
        (g : GL ι (AdeleRing R K)) :=
  (rfl)

@[simp]
theorem coe_maximalCompactProdEquiv_apply_snd (U : Subgroup (GL ι (FiniteAdeleRing R K)))
    (g : maximalCompactProd R K ι U) :
    ((maximalCompactProdEquiv R K ι U g).2 : GL ι (FiniteAdeleRing R K)) =
      GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))
        (g : GL ι (AdeleRing R K)) :=
  (rfl)

/-- **The adelic compact subgroup `K_∞ⁱ × U` is compact when `U` is**: it is the image of the
compact set `K_∞ⁱ × U` under the continuous map assembling an invertible adelic matrix from its
components. -/
theorem isCompact_maximalCompactProd {U : Subgroup (GL ι (FiniteAdeleRing R K))}
    (hU : IsCompact (U : Set (GL ι (FiniteAdeleRing R K)))) :
    IsCompact (maximalCompactProd R K ι U : Set (GL ι (AdeleRing R K))) := by
  have h : (maximalCompactProd R K ι U : Set (GL ι (AdeleRing R K))) =
      (splitGL R K ι).symm '' ((InfiniteAdeleRing.maximalCompact K ι : Set _) ×ˢ (U : Set _)) :=
    ((splitGL R K ι).toEquiv.image_symm_eq_preimage _).symm
  rw [h]
  exact (InfiniteAdeleRing.isCompact_maximalCompact.prod hU).image
    GeneralLinearGroup.continuous_prodEquiv_symm

/-! ### The full adelic compact subgroup of a mixed `K₀`/`K₁` level of `GL₂` -/

/-- **The full adelic compact subgroup of a mixed `K₀`/`K₁` level of `GL₂` is compact**: `O(2)` at
the real places, `U(2)` at the complex places, and at each finite place `v` the level `K₁(𝔭_vⁿᵛ)`
if `v ∈ T` and `K₀(𝔭_vⁿᵛ)` otherwise, when the residue fields of `R` are finite. -/
theorem isCompact_maximalCompactProd_mixedLevel [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    IsCompact (maximalCompactProd R K (Fin 2) (FiniteAdeleRing.mixedLevel K n T) :
      Set (GL (Fin 2) (AdeleRing R K))) :=
  isCompact_maximalCompactProd (FiniteAdeleRing.isCompact_mixedLevel K n T)

end AdeleRing

end NumberField
