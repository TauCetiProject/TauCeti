/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.EntryFamily
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Lattice.Completion
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Topology
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.RepresentationTheory.Continuous.StableLattice.Basic

/-!
# Stabilizers of lattices in the finite adelic points

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `V` be a finite-dimensional representation of `G`. A full `𝒪_v`-lattice `Λ_v` of
`K_v ⊗[K] V` has a stabilizer in `G(K_v)`, and a family `Λ = (Λ_v)_v` of such lattices, one at each
finite place, has a stabilizer in `G(𝔸_{K,f})`: the points whose component at every `v` stabilizes
`Λ_v`. An `R`-lattice `L` of `V` gives the family of its completions `L_v`
(`Submodule.completionAt`).

The families considered here agree with the completions of some `L` at almost all places. The choice
of `L` does not matter, because two lattices of `V` have the same completion at almost all places.
For such a family the stabilizer is open, and it is compact if `V` is faithful and the residue
fields of `R` are finite. Conversely, every compact subgroup of `G(𝔸_{K,f})` stabilizes a family of
this kind. So, if `V` is faithful and the residue fields of `R` are finite, the stabilizers of
lattices are cofinal among the compact open subgroups of `G(𝔸_{K,f})`.

In this last statement the family cannot be replaced by the completions of a lattice `L` given in
advance. For instance, let `G = GL₂` over `ℚ` and let `g ∈ GL₂(𝔸_{ℚ,f})` have the component
`diag(p, 1)` at a prime `p` and the component `1` elsewhere. The conjugate by `g` of the stabilizer
of `(ℤ_q²)_q` is the stabilizer of the translated family
(`TauCeti.AdelicPoints.latticeStabilizer_map_pointsAction`). Its lattice at `p` is `pℤ_p ⊕ ℤ_p`, and
the conjugate does not stabilize `ℤ_p²`.

The proofs compare a lattice `L` with the lattice spanned by a basis of `V`. The stabilizer of the
latter in `G(K_v)` consists of the points with integral matrix, so it is cut out by the integrality
of finitely many elements of `H`, the same ones at every place.

## Main declarations

* `TauCeti.AdelicPoints.localLatticeStabilizer`, `TauCeti.AdelicPoints.latticeStabilizer`: the
  stabilizer of a lattice in `G(K_v)`, and of a family of lattices in `G(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.isOpen_localLatticeStabilizer`,
  `TauCeti.AdelicPoints.isCompact_localLatticeStabilizer`: the stabilizer of a lattice in `G(K_v)`
  is open, and compact if `V` is faithful and the residue field at `v` is finite.
* `TauCeti.AdelicPoints.exists_le_localLatticeStabilizer`: a compact subgroup of `G(K_v)` stabilizes
  a lattice.
* `TauCeti.AdelicPoints.isOpen_latticeStabilizer`,
  `TauCeti.AdelicPoints.isCompact_latticeStabilizer`: the stabilizer in `G(𝔸_{K,f})` of a family of
  lattices that agrees with the completions of `L` at almost all places is open, and compact if `V`
  is faithful and the residue fields of `R` are finite.
* `TauCeti.AdelicPoints.exists_le_latticeStabilizer`: a compact subgroup of `G(𝔸_{K,f})` stabilizes
  such a family.
* `TauCeti.IntegralModel.SIntegerModel.eventually_level_eq_localLatticeStabilizer`: for a faithful
  representation, the integral points of an integral model of `G` are the stabilizer of `L_v` at
  almost all places `v`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §2.1, p. 11, and §8.7, pp. 28–29.
-/

public section

open IsDedekindDomain Filter Submodule ValuativeRel WithConv
open scoped Pointwise TensorProduct

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

namespace AdelicPoints

section Local

variable (V : Type*) [AddCommGroup V] [Module K V] [Comodule K H V] {v : HeightOneSpectrum R}

/-- The stabilizer in `G(K_v)` of an `𝒪_v`-submodule `Λ` of `K_v ⊗[K] V`, for a representation `V`
of `G`: the points `g` with `g Λ = Λ`. -/
noncomputable def localLatticeStabilizer
    (Λ : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)) :
    Subgroup (LocalPoints R K H v) :=
  (MulAction.stabilizer _ (Λ : Set (v.adicCompletion K ⊗[K] V))).comap (Comodule.pointsAction V)

variable {V} {Λ : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)}

/-- A local point stabilizes `Λ` exactly when its action does. -/
@[simp]
theorem mem_localLatticeStabilizer {g : LocalPoints R K H v} :
    g ∈ localLatticeStabilizer V Λ ↔
      Comodule.pointsAction V g • (Λ : Set (v.adicCompletion K ⊗[K] V)) = Λ :=
  Iff.rfl

/-- A local point stabilizes `Λ` exactly when it and its inverse map `Λ` into itself. -/
theorem mem_localLatticeStabilizer_iff_mapsTo {g : LocalPoints R K H v} :
    g ∈ localLatticeStabilizer V Λ ↔
      (∀ x ∈ Λ, Comodule.pointsAction V g x ∈ Λ) ∧ ∀ x ∈ Λ, Comodule.pointsAction V g⁻¹ x ∈ Λ := by
  simp only [mem_localLatticeStabilizer, ← MulAction.mem_stabilizer_iff,
    mem_stabilizer_set_iff_mapsTo, ← map_inv, Set.MapsTo, SetLike.mem_coe, LinearEquiv.smul_def]

/-- A subgroup of `G(K_v)` stabilizes `Λ` exactly when its elements map `Λ` into itself. -/
theorem le_localLatticeStabilizer_iff {U : Subgroup (LocalPoints R K H v)} :
    U ≤ localLatticeStabilizer V Λ ↔
      ∀ g ∈ U, ∀ x ∈ Λ, Comodule.pointsAction (R := K) (H := H) V g x ∈ Λ :=
  ⟨fun h _ hg ↦ (mem_localLatticeStabilizer_iff_mapsTo.1 (h hg)).1,
    fun h g hg ↦ mem_localLatticeStabilizer_iff_mapsTo.2 ⟨h g hg, h _ (inv_mem hg)⟩⟩

/-- The stabilizer of the translate `g Λ` is the conjugate by `g` of the stabilizer of `Λ`. -/
theorem localLatticeStabilizer_map_pointsAction (g : LocalPoints R K H v) :
    localLatticeStabilizer (H := H) V (Λ.map
      ((Comodule.pointsAction V g).restrictScalars (v.adicCompletionIntegers K)).toLinearMap) =
        MulAut.conj g • localLatticeStabilizer V Λ := by
  have h : (Λ.map ((Comodule.pointsAction V g).restrictScalars
      (v.adicCompletionIntegers K)).toLinearMap : Set (v.adicCompletion K ⊗[K] V)) =
        Comodule.pointsAction V g • (Λ : Set (v.adicCompletion K ⊗[K] V)) := by
    simp only [map_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      ← Set.image_smul, LinearEquiv.smul_def]
  ext x
  simp only [mem_conj_smul, mem_localLatticeStabilizer, h, map_mul, map_inv, mul_smul,
    inv_smul_eq_iff]

variable (V Λ)

/-- **The stabilizer of a lattice is open** in `G(K_v)`. -/
theorem isOpen_localLatticeStabilizer [Λ.IsFullLattice (v.adicCompletion K)] :
    IsOpen (localLatticeStabilizer (H := H) V Λ : Set (LocalPoints R K H v)) := by
  have := Module.Finite.of_isFullLattice (A := v.adicCompletion K) Λ
  have : Module.Finite K V := .of_finite_tensorProduct_of_faithfullyFlat (v.adicCompletion K)
  let : TopologicalSpace (v.adicCompletion K ⊗[K] V) := moduleTopology (v.adicCompletion K) _
  have : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V) := ⟨rfl⟩
  obtain ⟨Λ', hΛ', h⟩ := IsFullLattice.exists_integer_coe_eq Λ
  rw [localLatticeStabilizer, ← h]
  exact (IsFullLattice.isOpen_stabilizer Λ').preimage (Comodule.continuous_pointsAction V)

/-- **A compact group of local points stabilizes a lattice**, which can be chosen to contain a given
full lattice `Λ`. -/
theorem exists_le_localLatticeStabilizer [Λ.IsFullLattice (v.adicCompletion K)]
    {U : Subgroup (LocalPoints R K H v)} (hU : IsCompact (U : Set (LocalPoints R K H v))) :
    ∃ Λ' : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V),
      Λ ≤ Λ' ∧ Λ'.IsFullLattice (v.adicCompletion K) ∧ U ≤ localLatticeStabilizer V Λ' := by
  have := Module.Finite.of_isFullLattice (A := v.adicCompletion K) Λ
  have : Module.Finite K V := .of_finite_tensorProduct_of_faithfullyFlat (v.adicCompletion K)
  let : TopologicalSpace (v.adicCompletion K ⊗[K] V) := moduleTopology (v.adicCompletion K) _
  have : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V) := ⟨rfl⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU
  obtain ⟨Λ₀, hΛ₀, h₀⟩ := IsFullLattice.exists_integer_coe_eq Λ
  let ρ : Representation (v.adicCompletion K) U (v.adicCompletion K ⊗[K] V) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      ((Comodule.pointsAction V).comp U.subtype)
  obtain ⟨Λ₁, h₀₁, hΛ₁, hstab⟩ := ρ.exists_le_stable_lattice (fun x ↦
    (continuous_linearEquiv_apply (K := v.adicCompletion K)
      (V := v.adicCompletion K ⊗[K] V)).comp
      (((Comodule.continuous_pointsAction V).comp continuous_subtypeVal).prodMk
        continuous_const)) Λ₀
  obtain ⟨Λ', hΛ', h⟩ := IsFullLattice.exists_adicCompletionIntegers_coe_eq Λ₁
  have hmem (x) : x ∈ Λ' ↔ x ∈ Λ₁ := Set.ext_iff.1 h x
  refine ⟨Λ', fun x hx ↦ (hmem x).2 (h₀₁ ((Set.ext_iff.1 h₀ x).2 hx)), hΛ',
    le_localLatticeStabilizer_iff.2 fun g hg x hx ↦ ?_⟩
  -- by definition, `ρ` is the action of points restricted to `U`
  have hρ (u : U) (y) : ρ u y = Comodule.pointsAction V (u : LocalPoints R K H v) y := rfl
  simpa only [hρ, hmem] using hstab ⟨g, hg⟩ x ((hmem x).1 hx)

/-- **The stabilizer of a lattice is compact** in `G(K_v)`, for a faithful representation and a
place with finite residue field. -/
theorem isCompact_localLatticeStabilizer {V : Type u} [AddCommGroup V] [Module K V] [Comodule K H V]
    (hV : Comodule.IsFaithful (k := K) (H := H) (V := V)) [Finite (R ⧸ v.asIdeal)]
    (Λ : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    [Λ.IsFullLattice (v.adicCompletion K)] :
    IsCompact (localLatticeStabilizer (H := H) V Λ : Set (LocalPoints R K H v)) := by
  let : TopologicalSpace (v.adicCompletion K ⊗[K] V) := moduleTopology (v.adicCompletion K) _
  have : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V) := ⟨rfl⟩
  obtain ⟨Λ', hΛ', h⟩ := IsFullLattice.exists_integer_coe_eq Λ
  rw [localLatticeStabilizer, ← h]
  exact hV.isClosedEmbedding_pointsAction.isCompact_preimage (IsFullLattice.isCompact_stabilizer Λ')

variable {V} in
/-- **The stabilizer of the lattice spanned by a basis** `b` of `V` consists of the points `g` with
integral matrix: the matrix entries of `g` in the basis `b` and those of its inverse lie in `𝒪_v`.
These entries are the values at `g` of the entry family of the coordinate morphism of `b`. -/
theorem mem_localLatticeStabilizer_span_range_iff {n : ℕ} (b : Module.Basis (Fin n) K V)
    {g : LocalPoints R K H v} :
    g ∈ localLatticeStabilizer V
        (span (v.adicCompletionIntegers K) (Set.range (b.baseChange (v.adicCompletion K)))) ↔
      ∀ s, g (GeneralLinear.entryFamily (Comodule.coordinateBialgHom (H := H) b) s) ∈
        v.adicCompletionIntegers K := by
  let b' := b.baseChange (v.adicCompletion K)
  let r (x : LocalPoints R K H v) := GeneralLinear.pointsMulEquiv n
    (BialgHom.mapDomain (Comodule.coordinateBialgHom (H := H) b) x)
  -- `r x` is the matrix of the action of `x` in the basis `b'`
  have hr (x : LocalPoints R K H v) :
      LinearMap.toMatrix b' b' (Comodule.pointsAction V x).toLinearMap = (r x).val := by
    rw [← Comodule.pointsMulEquivOfBasis_mapDomain_coordinateBialgHom b x,
      GeneralLinear.pointsMulEquivOfBasis_apply, b'.toMatrix_matrixLinearEquiv]
  have hent (x : LocalPoints R K H v) : (∀ y ∈ span (v.adicCompletionIntegers K) (Set.range b'),
      Comodule.pointsAction V x y ∈ span (v.adicCompletionIntegers K) (Set.range b')) ↔
        ∀ i j, (r x).val i j ∈ v.adicCompletionIntegers K := by
    have h := b'.mapsTo_span_range_iff_forall_toMatrix_mem (A := v.adicCompletionIntegers K)
      (Comodule.pointsAction V x).toLinearMap
    rw [hr] at h
    simpa only [Set.MapsTo, SetLike.mem_coe, LinearEquiv.coe_toLinearMap, Set.mem_range,
      ValuationSubring.algebraMap_apply, Subtype.exists, exists_prop, exists_eq_right] using h
  have hinv : r g⁻¹ = (r g)⁻¹ := by simp only [r, map_inv]
  have hentries (s) : g (GeneralLinear.entryFamily (Comodule.coordinateBialgHom (H := H) b) s) =
      (r g).entriesAndInv s :=
    (congrFun (GeneralLinear.entriesAndInv_pointsMulEquiv_mapDomain _ g) s).symm
  rw [mem_localLatticeStabilizer_iff_mapsTo, hent, hent, hinv]
  simp only [hentries, Sum.forall, Prod.forall,
    Matrix.GeneralLinearGroup.entriesAndInv_inl, Matrix.GeneralLinearGroup.entriesAndInv_inr]

end Local

section Global

variable (V : Type*) [AddCommGroup V] [Module K V] [Comodule K H V]

/-- The stabilizer in `G(𝔸_{K,f})` of a family of `𝒪_v`-submodules `Λ_v` of `K_v ⊗[K] V`, one at
each finite place `v`: the finite adelic points whose component at every `v` stabilizes `Λ_v`. -/
noncomputable def latticeStabilizer (Λ : ∀ v : HeightOneSpectrum R,
    Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)) :
    Subgroup (FiniteAdelicPoints R K H) :=
  productLevel fun v ↦ localLatticeStabilizer V (Λ v)

variable {V} {Λ : ∀ v : HeightOneSpectrum R,
    Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)}

/-- A finite adelic point stabilizes a family of lattices exactly when its component at every finite
place `v` stabilizes the lattice at `v`. -/
@[simp]
theorem mem_latticeStabilizer {x : FiniteAdelicPoints R K H} :
    x ∈ latticeStabilizer V Λ ↔
      ∀ v, finiteLocalProjection R K H v x ∈ localLatticeStabilizer V (Λ v) :=
  mem_productLevel

/-- The stabilizer of the translate `(g_v Λ_v)_v` of a family of lattices is the conjugate by `g` of
the stabilizer of the family. -/
theorem latticeStabilizer_map_pointsAction (g : FiniteAdelicPoints R K H) :
    latticeStabilizer (H := H) V (fun v ↦ (Λ v).map
      ((Comodule.pointsAction V (finiteLocalProjection R K H v g)).restrictScalars
        (v.adicCompletionIntegers K)).toLinearMap) = MulAut.conj g • latticeStabilizer V Λ := by
  ext x
  simp only [mem_latticeStabilizer, localLatticeStabilizer_map_pointsAction, mem_conj_smul,
    map_mul, map_inv]

variable [Module R V] [IsScalarTower R K V] (L : Submodule R V) [L.IsFullLattice K]

variable (K H) in
/-- At almost all places `v`, the stabilizer of `L_v` is cut out by the integrality of finitely many
coordinate functions, the same ones at every place. At the identity of `G` they are integral at all
places. -/
private theorem exists_eventually_mem_localLatticeStabilizer_iff :
    ∃ e : Finset H, (∀ v : HeightOneSpectrum R, ∀ h ∈ e,
        (1 : LocalPoints R K H v) h ∈ v.adicCompletionIntegers K) ∧
      ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ g : LocalPoints R K H v,
        g ∈ localLatticeStabilizer V (L.completionAt K v) ↔
          ∀ h ∈ e, g h ∈ v.adicCompletionIntegers K := by
  classical
  have : Module.Finite K V := .of_isFullLattice (A := K) L
  let b := Module.finBasis K V
  -- for the lattice spanned by `b` this holds at every place
  have he (v : HeightOneSpectrum R) (g : LocalPoints R K H v) :
      g ∈ localLatticeStabilizer V ((span R (Set.range b)).completionAt K v) ↔
        ∀ h ∈ Finset.univ.image (GeneralLinear.entryFamily (Comodule.coordinateBialgHom b)),
          g h ∈ v.adicCompletionIntegers K := by
    rw [completionAt_span_range, mem_localLatticeStabilizer_span_range_iff]
    simp only [Finset.forall_mem_image, Finset.mem_univ, true_imp_iff]
  refine ⟨_, fun v ↦ (he v 1).1 (one_mem _), ?_⟩
  filter_upwards [eventually_completionAt_eq (K := K) L (span R (Set.range b))] with v hv g
  rw [hv, he]

variable (V) in
/-- **The components of a compact set stabilize a lattice at almost all places**: for a compact set
`C` of finite adelic points and a full lattice `L` of `V`, at almost all places `v` the components
of all points of `C` stabilize `L_v`. -/
theorem eventually_forall_mem_localLatticeStabilizer {C : Set (FiniteAdelicPoints R K H)}
    (hC : IsCompact C) :
    ∀ᶠ v in cofinite, ∀ x ∈ C,
      finiteLocalProjection R K H v x ∈ localLatticeStabilizer V (L.completionAt K v) := by
  obtain ⟨e, -, he⟩ := exists_eventually_mem_localLatticeStabilizer_iff K H L
  filter_upwards [he, (eventually_all_finset e).2 fun h _ ↦
    RestrictedProduct.eventually_forall_mem_open_of_isCompact
      (hC.image (f := fun x ↦ x h) (PointTopology.continuous_eval_ofConv h) :)] with v hv hint x hx
  rw [hv]
  intro h hh
  rw [finiteLocalProjection_apply_apply]
  exact hint h hh _ (Set.mem_image_of_mem _ hx) _ (Valued.isOpen_valuationSubring _) subset_rfl

/-- **The stabilizer of a family of lattices is open** in `G(𝔸_{K,f})`, if at almost all places the
family consists of the completions of one full lattice `L` of `V`. For the family of all completions
of `L` this is the stabilizer of `L`. -/
theorem isOpen_latticeStabilizer (hΛ : ∀ v, (Λ v).IsFullLattice (v.adicCompletion K))
    (hL : ∀ᶠ v in cofinite, Λ v = L.completionAt K v) :
    IsOpen (latticeStabilizer (H := H) V Λ : Set (FiniteAdelicPoints R K H)) := by
  obtain ⟨e, he₁, he⟩ := exists_eventually_mem_localLatticeStabilizer_iff K H L
  -- at almost all places the points that are integral on `e` stabilize `Λ_v = L_v`
  rw [latticeStabilizer]
  refine isOpen_productLevel_of_mem_nhds (fun v ↦ isOpen_localLatticeStabilizer V (Λ v))
    ((biInter_finset_mem e).2 fun h hh ↦ ((FiniteAdeleRing.isOpen_integralAdeles R K).preimage
      (PointTopology.continuous_eval_ofConv h)).mem_nhds
        (FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_)) ?_
  · rw [← finiteLocalProjection_apply_apply, map_one]
    exact he₁ v h hh
  · filter_upwards [hL, he] with v hΛv hv x hx
    rw [hΛv, hv]
    intro h hh
    rw [finiteLocalProjection_apply_apply]
    exact FiniteAdeleRing.mem_integralAdeles.1 (Set.mem_iInter₂.1 hx h hh) v

/-- **Compact groups of finite adelic points stabilize lattices.** For a full lattice `L` of `V`,
every compact subgroup of `G(𝔸_{K,f})` stabilizes a family of lattices `Λ_v ⊇ L_v` with
`Λ_v = L_v` at almost all places. -/
theorem exists_le_latticeStabilizer {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∃ Λ : ∀ v : HeightOneSpectrum R,
        Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V),
      (∀ v, (Λ v).IsFullLattice (v.adicCompletion K)) ∧ (∀ v, L.completionAt K v ≤ Λ v) ∧
      (∀ᶠ v in cofinite, Λ v = L.completionAt K v) ∧ U ≤ latticeStabilizer V Λ := by
  classical
  have hUv (v : HeightOneSpectrum R) :
      IsCompact (U.map (finiteLocalProjection R K H v) : Set (LocalPoints R K H v)) :=
    hU.image (continuous_finiteLocalProjection v)
  choose Λ' hle hfull hstab using fun v ↦
    exists_le_localLatticeStabilizer V (L.completionAt K v) (hUv v)
  let P (v : HeightOneSpectrum R) : Prop :=
    U.map (finiteLocalProjection R K H v) ≤ localLatticeStabilizer V (L.completionAt K v)
  refine ⟨fun v ↦ if P v then L.completionAt K v else Λ' v, fun v ↦ ?_, fun v ↦ ?_, ?_,
    fun x hx ↦ mem_latticeStabilizer.2 fun v ↦ ?_⟩
  · dsimp only
    split_ifs
    exacts [inferInstance, hfull v]
  · dsimp only
    split_ifs
    exacts [le_rfl, hle v]
  · filter_upwards [eventually_forall_mem_localLatticeStabilizer V L hU] with v hv
    refine ite_eq_left ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hv x hx
  · split_ifs with h
    exacts [h (Subgroup.mem_map_of_mem _ hx), hstab v (Subgroup.mem_map_of_mem _ hx)]

end Global

end AdelicPoints

namespace IntegralModel.SIntegerModel

open AdelicPoints

variable {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

section

variable {V : Type*} [AddCommGroup V] [Module K V] [Comodule K H V] [Module R V]
  [IsScalarTower R K V] (L : Submodule R V)

/-- **Integral points stabilize a lattice at almost all places.** For an integral model of `G` away
from a finite set of places and a full lattice `L` of any representation, the integral points at `v`
stabilize `L_v` at almost all places `v`. -/
theorem eventually_level_le_localLatticeStabilizer (hS : S.Finite) [L.IsFullLattice K] :
    ∀ᶠ v in cofinite, M.level v ≤ localLatticeStabilizer V (L.completionAt K v) := by
  obtain ⟨e, -, he⟩ := exists_eventually_mem_localLatticeStabilizer_iff K H L
  filter_upwards [he,
    (eventually_all_finset e).2 fun h _ ↦ M.eventually_mapsTo_level hS h] with v hv hM g hg
  rw [hv]
  exact fun h hh ↦ hM h hh hg

end

section Faithful

variable {V : Type u} [AddCommGroup V] [Module K V] [Comodule K H V] [Module R V]
  [IsScalarTower R K V]

/-- **The integral points are the stabilizer of a lattice at almost all places.** For an integral
model of `G` away from a finite set of places and a full lattice `L` of a faithful representation,
the group of integral points at `v` is the stabilizer of `L_v` at almost all places `v`. -/
theorem eventually_level_eq_localLatticeStabilizer (hS : S.Finite)
    (hV : Comodule.IsFaithful (k := K) (H := H) (V := V)) (L : Submodule R V) [L.IsFullLattice K] :
    ∀ᶠ v in cofinite, M.level v = localLatticeStabilizer V (L.completionAt K v) := by
  have := hV.finite
  let b := Module.finBasis K V
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  have hgen := GeneralLinear.adjoin_range_entryFamily
    ((Comodule.coordinateBialgHom_surjective_iff_isFaithful (H := H) b).2 hV)
  filter_upwards [M.eventually_level_le_localLatticeStabilizer L hS,
    eventually_completionAt_eq (K := K) L (span R (Set.range b)),
    (eventually_all_finset t).2 fun a _ ↦
      FiniteAdeleRing.eventually_forall_algHom_mem_adicCompletionIntegers (R := R)
        (a := M.genericFiberEquiv (1 ⊗ₜ a)) (hgen ▸ Algebra.mem_top)] with v hle hL ht'
  refine le_antisymm hle fun g hg ↦ ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · rw [M.level_of_notMem hv, M.mem_localPoints_iff_of_adjoin_eq_top v hv ht]
    rw [hL, completionAt_span_range] at hg
    exact fun a ha ↦ ht' a ha g.ofConv (Set.forall_mem_range.2
      ((mem_localLatticeStabilizer_span_range_iff b).1 hg))

end Faithful

end IntegralModel.SIntegerModel

namespace AdelicPoints

open IntegralModel

/-- **The stabilizer of a family of lattices is compact** in `G(𝔸_{K,f})`, for a faithful
representation `V`, if the residue fields of `R` are finite and at almost all places the family
consists of the completions of one full lattice `L` of `V`. For the family of all completions of `L`
this is the stabilizer of `L`. -/
theorem isCompact_latticeStabilizer {V : Type u} [AddCommGroup V] [Module K V] [Comodule K H V]
    [Module R V] [IsScalarTower R K V] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (hV : Comodule.IsFaithful (k := K) (H := H) (V := V)) (L : Submodule R V) [L.IsFullLattice K]
    {Λ : ∀ v : HeightOneSpectrum R,
      Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)}
    (hΛ : ∀ v, (Λ v).IsFullLattice (v.adicCompletion K))
    (hL : ∀ᶠ v in cofinite, Λ v = L.completionAt K v) :
    IsCompact (latticeStabilizer (H := H) V Λ : Set (FiniteAdelicPoints R K H)) := by
  have := hV.finiteType
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  refine M.isCompact_productLevel Set.finite_empty
    (fun v ↦ isCompact_localLatticeStabilizer hV (Λ v)) ?_
  filter_upwards [hL, M.eventually_level_eq_localLatticeStabilizer Set.finite_empty hV L]
    with v h hM
  exact (h ▸ hM).ge

end AdelicPoints

end TauCeti
