/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Map
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Instances.Matrix

/-!
# The adelic unitary groups of a CM field and their levels

Let `E` be a CM field with complex conjugation `x ↦ conj x`, `E_∞ = ∏_w E_w` its infinite adeles,
`𝔸_f` its finite adeles, with the conjugation transported to both
(`NumberField.IsCMField.infiniteAdeleConj`, `NumberField.IsCMField.finiteAdeleConj`), and
`Ô ⊆ 𝔸_f` the integral finite adeles. For a finite index set `ι` (of size `n`), this file defines
the **finite adelic unitary group** `G_f = U(1_n)(𝔸_f) = {g ∈ GL_n(𝔸_f) : g* g = 1}`, where
`g* = (conj g)ᵀ` is the conjugate transpose, with the subspace topology of `GL_n(𝔸_f)`; it is
Mathlib's unitary subgroup `unitarySubgroup (GL ι 𝔸ᶠ[E])`, which is `Matrix.unitaryGroupOf 1`
(`Matrix.unitaryGroupOf_one`). Then:

* The component `g_w ∈ GL_n(E_w)` of `g ∈ G_f` at a finite place `w` is a continuous group
  homomorphism `TauCeti.finiteAdelicUnitaryGroup.proj`.
* `K₀ = G_f ∩ GL_n(Ô)`, the intersection of `G_f` with the image of
  `IsDedekindDomain.FiniteAdeleRing.integralGL`, is the subgroup of unitary matrices with integral
  entries: the inverse `g⁻¹ = g*` of such a matrix is integral as well, since conjugation preserves
  `Ô`. Equivalently, `K₀` consists of the `g` whose component `g_w` lies in `GL_n(𝒪_w)` at every
  finite place `w`, and `integralGL` identifies the unitary subgroup of `GL_n(Ô)` with `K₀`.
* `K₀` is open in `G_f`, as `GL_n(Ô)` is open in `GL_n(𝔸_f)`
  (`IsDedekindDomain.FiniteAdeleRing.isOpenEmbedding_integralGL`), and compact; so `G_f` is
  locally compact.
* A **level** is an open subgroup `K` of `G_f` contained in `K₀`. A level is compact, of finite
  index in `K₀`, and the levels are stable under finite intersections.
* At a finite place `w` and its conjugate place `conj w`
  (`IsDedekindDomain.HeightOneSpectrum.conjPlace`), the components of `g ∈ G_f` determine each
  other: `g_{conj w}` is the inverse transpose of the image of `g_w` under the isomorphism
  `E_w ≃ E_{conj w}` extending the conjugation of `E`. When `conj w ≠ w`, that is when the place
  of `E⁺` below `w` splits in `E`, these are components at two different places.

For a sign vector `s ∈ {±1}^ι`, used at every infinite place, the **archimedean adelic unitary
group** is `G_∞(s) = U(diag s)(E_∞)`, which only needs `E` to be an algebraic CM field and is
locally compact for a number field `E`, and the **adelic unitary group** is
`G(s) = G_∞(s) × G_f ⊆ GL_n(E_∞) × GL_n(𝔸_f)` (Mathlib's `Matrix.GeneralLinearGroup.prodEquiv`
identifies `GL_n(E_∞) × GL_n(𝔸_f)` with `GL_n(𝔸)`). Its elements are the pairs of matrices
preserving the forms `diag(s)` and `1_n`.

The levels index the spaces of automorphic forms on unitary groups over `E` and their Hecke
operators; `G(s)` acts on the hermitian spaces with an adelic frame
(`TauCeti.FramedHermitianSpace`).

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup E ι`: the group `G_f`.
* `TauCeti.finiteAdelicUnitaryGroup.proj E ι w`: the component `G_f → GL_n(E_w)` at a finite
  place `w`.
* `TauCeti.integralAdelicUnitaryGroup E ι`: its subgroup `K₀ = G_f ∩ GL_n(Ô)`, and
  `TauCeti.integralAdelicUnitaryGroupEquiv E ι`: the isomorphism from the unitary subgroup of
  `GL_n(Ô)` onto `K₀` induced by `integralGL`.
* `TauCeti.IsUnitaryLevel K`: `K` is a level, an open subgroup of `G_f` contained in `K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.map ι f hf`: the entrywise map `G_f(K) → G_f(L)` of a ring
  homomorphism `f` of finite adeles commuting with conjugation, and
  `TauCeti.finiteAdelicUnitaryGroup.mapEquiv ι e`: the transport `G_f(K) ≃ G_f(L)` along a field
  isomorphism `e : K ≃+* L`.
* `TauCeti.infiniteAdelicUnitaryGroup E s`, `TauCeti.adelicUnitaryGroup E s`: `G_∞(s)` and
  `G(s)`, with the finite component `TauCeti.adelicUnitaryGroup.finitePart : G(s) → G_f`, the
  embedding `TauCeti.adelicUnitaryGroup.ofFinite : G_f → G(s)`, `g ↦ (1, g)`, their archimedean
  counterparts `TauCeti.adelicUnitaryGroup.infinitePart : G(s) → G_∞(s)` and
  `TauCeti.adelicUnitaryGroup.ofInfinite : G_∞(s) → G(s)`, `g ↦ (g, 1)`, and the element
  `TauCeti.adelicUnitaryGroup.ofMatrix` of `G(s)` defined by a pair of matrices preserving the
  forms.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup_one`: `G_∞(1)` is the unitary subgroup of `GL_n(E_∞)`.
* `TauCeti.infiniteAdelicUnitaryGroup_neg`, `TauCeti.adelicUnitaryGroup_neg`: negating the signs
  keeps `G_∞(s)` and `G(s)`, so `g ↦ g⁻` (`TauCeti.adelicUnitaryGroup.negEquiv`) identifies `G(s)`
  with `G(-s)` keeping the matrices, and `x ↦ x⁻` (`TauCeti.infiniteAdelicUnitaryGroup.negEquiv`)
  identifies `G_∞(s)` with `G_∞(-s)`, both as topological groups, and `g⁻` has the components
  `(g_∞)⁻` and `g_f` (`TauCeti.adelicUnitaryGroup.infinitePart_negEquiv`,
  `TauCeti.adelicUnitaryGroup.finitePart_negEquiv`). The same isomorphisms onto signs `s'` only
  equal to `-s` are `TauCeti.adelicUnitaryGroup.negEquivOfEq` and
  `TauCeti.infiniteAdelicUnitaryGroup.negEquivOfEq`, and `g ↦ g⁻` is its own inverse
  (`TauCeti.adelicUnitaryGroup.symm_negEquivOfEq_neg_neg`).
* `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace`: the components of `g ∈ G_f` at a finite
  place and at its conjugate; `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_eq_one_iff`:
  triviality at `conj w` is equivalent to triviality at `w`;
  `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_mem_range_iff`:
  one of them is integral exactly when the other is.
* `TauCeti.finiteAdelicUnitaryGroup.ext_proj`: an element of `G_f` is determined by its
  components at the finite places.
* `TauCeti.mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL`: `K₀ = G_f ∩ GL_n(Ô)`;
  `TauCeti.mem_integralAdelicUnitaryGroup_iff`: `K₀` is the set of `g ∈ G_f` with integral
  entries, and `TauCeti.mem_integralAdelicUnitaryGroup_iff_forall_place`: the set of `g` with
  `g_w ∈ GL_n(𝒪_w)` at every finite place `w`.
* `TauCeti.isOpen_integralAdelicUnitaryGroup`, `TauCeti.isCompact_integralAdelicUnitaryGroup`:
  `K₀` is open and compact.
* `TauCeti.isUnitaryLevel_integralAdelicUnitaryGroup`: `K₀` is a level;
  `TauCeti.IsUnitaryLevel.isCompact`, `TauCeti.IsUnitaryLevel.relIndex_ne_zero`,
  `TauCeti.IsUnitaryLevel.inf`, `TauCeti.IsUnitaryLevel.mono`: levels are compact, of finite
  index in `K₀`, and stable under intersections and enlargement inside `K₀`.
* `TauCeti.exists_mem_adelicUnitaryGroup_iff`: an adelic matrix lies in `G(s)` exactly when it
  preserves the form `diag(s)` at the infinite places and `1_n` at the finite places.
* `TauCeti.finiteAdelicUnitaryGroup.continuous_proj`,
  `TauCeti.adelicUnitaryGroup.continuous_finitePart`,
  `TauCeti.adelicUnitaryGroup.continuous_ofFinite`,
  `TauCeti.adelicUnitaryGroup.continuous_infinitePart`,
  `TauCeti.adelicUnitaryGroup.continuous_ofInfinite`: the component maps are continuous.

* `TauCeti.finiteAdelicUnitaryGroup.map_id`, `TauCeti.finiteAdelicUnitaryGroup.map_comp_map`,
  `TauCeti.finiteAdelicUnitaryGroup.mapEquiv_symm`,
  `TauCeti.finiteAdelicUnitaryGroup.mapEquiv_refl`,
  `TauCeti.finiteAdelicUnitaryGroup.mapEquiv_trans`: identity, composition and inverse;
  `TauCeti.finiteAdelicUnitaryGroup.unitarySubgroupUnitsEquiv_map`: `map` is `Matrix.unitaryMap`
  on unitary matrices; `TauCeti.finiteAdelicUnitaryGroup.proj_mapEquiv`: transport at a place;
  `TauCeti.finiteAdelicUnitaryGroup.coe_proj_eq_mapMatrix`: the component at a place of the
  unitary matrix;
  `TauCeti.finiteAdelicUnitaryGroup.continuous_map`,
  `TauCeti.finiteAdelicUnitaryGroup.continuous_mapEquiv`: continuity.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §§2, 4.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 5.

## Attribution

The objects defined here, `G_f`, `K₀`, the levels, `G_∞(s)` and `G(s)`, the relation between the
components of `g ∈ G_f` at a place and at its conjugate, and the statement on the elements of
`G(s)`, are those of `New.Gf`, `New.stdLevel`, `New.IsLevel`, `New.GInf`, `New.G`,
`New.Gf.atPlace_star` and `New.G.ofMatrix` in the files `src/Lib/Adelic/Unitary/Defs.lean`,
`src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` and `src/Lib/Adelic/Unitary/GramMatrix.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code.

`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_eq_one_iff` is adapted from
`New.isLocalRetraction_ofSplitPlace` in `src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`
of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

The isomorphisms `TauCeti.adelicUnitaryGroup.negEquiv` and
`TauCeti.infiniteAdelicUnitaryGroup.negEquiv` are those of `New.G.neg` as used in
`New.Exchange.isForm_neg_iff_and_integral_neg`, `src/New/Determinant/Exchange/RemovingPlanes.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

section FiniteAdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-! ### The finite adelic unitary group -/

/-- The **finite adelic unitary group** `G_f = U(1_n)(𝔸_f)` of a CM field `E`: the invertible
matrices `g` over the finite adeles of `E` with `g* g = 1`, where `g*` is the conjugate transpose
for the complex conjugation of the finite adeles. It is Mathlib's unitary subgroup of
`GL_n(𝔸_f)`, so that `TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup` describes membership
and `TauCeti.coe_inv_eq_star_of_mem_unitarySubgroup` inverses, and it is the unitary group
`Matrix.unitaryGroupOf 1` of the identity form (`Matrix.unitaryGroupOf_one`). It carries the
subspace topology of `GL_n(𝔸_f)`. -/
abbrev finiteAdelicUnitaryGroup : Subgroup (GL ι 𝔸ᶠ[E]) :=
  unitarySubgroup (GL ι 𝔸ᶠ[E])

variable {E ι}

variable (E ι) in
/-- The **component** `g ↦ g_w` of the finite adelic unitary group at a finite place `w`: the
homomorphism `G_f → GL_n(E_w)` reading each entry of `g` at `w`. -/
def finiteAdelicUnitaryGroup.proj (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup E ι →* GL ι (w.adicCompletion E) :=
  (GeneralLinearGroup.map (FiniteAdeleRing.proj E w).toRingHom).comp
    (finiteAdelicUnitaryGroup E ι).subtype

/-- The entries of the component `g_w` are the components at `w` of the entries of `g`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.proj_apply (w : HeightOneSpectrum (𝓞 E))
    (g : finiteAdelicUnitaryGroup E ι) (i j : ι) :
    (finiteAdelicUnitaryGroup.proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j =
      ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j w := by
  simp only [finiteAdelicUnitaryGroup.proj, AlgHom.toRingHom_eq_coe, MonoidHom.coe_comp,
    Subgroup.coe_subtype, Function.comp_apply, GeneralLinearGroup.map_apply, RingHom.coe_coe,
    ContinuousAlgHom.coe_coe, FiniteAdeleRing.proj_apply]

/-- The component `g ↦ g_w` at a finite place is continuous. -/
@[fun_prop]
theorem finiteAdelicUnitaryGroup.continuous_proj (w : HeightOneSpectrum (𝓞 E)) :
    Continuous (finiteAdelicUnitaryGroup.proj E ι w) :=
  (Continuous.generalLinearGroup_map (FiniteAdeleRing.proj E w).continuous).comp
    continuous_subtypeVal

/-- The component of `g ∈ G_f` at a finite place `w` is the component of `g` read in
`GL_n(𝔸_f)`. -/
theorem finiteAdelicUnitaryGroup.proj_eq_map (w : HeightOneSpectrum (𝓞 E))
    (g : finiteAdelicUnitaryGroup E ι) :
    finiteAdelicUnitaryGroup.proj E ι w g =
      GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E)
        (g : GL ι 𝔸ᶠ[E]) :=
  GeneralLinearGroup.ext fun i j ↦ by
    simp only [finiteAdelicUnitaryGroup.proj_apply, GeneralLinearGroup.map_apply,
      RingHom.coe_coe, FiniteAdeleRing.proj_apply]

/-- The determinant of the component of `g ∈ G_f` at a finite place `w` is the component at `w`
of the determinant of `g`. -/
theorem finiteAdelicUnitaryGroup.val_det_proj (w : HeightOneSpectrum (𝓞 E))
    (g : finiteAdelicUnitaryGroup E ι) :
    (GeneralLinearGroup.det (finiteAdelicUnitaryGroup.proj E ι w g) : w.adicCompletion E) =
      (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) w := by
  rw [finiteAdelicUnitaryGroup.proj_eq_map, GeneralLinearGroup.val_det_map, RingHom.coe_coe,
    FiniteAdeleRing.proj_apply]

/-- At each finite place, the component of a scalar matrix is the scalar of the local idele. -/
theorem finiteAdelicUnitaryGroup.proj_eq_scalar {g : finiteAdelicUnitaryGroup E ι}
    {z : (𝔸ᶠ[E])ˣ} (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z)
    (v : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι v g =
      GeneralLinearGroup.scalar ι (FiniteAdeleRing.unitsProj E v z) := by
  rw [finiteAdelicUnitaryGroup.proj_eq_map, hg, GeneralLinearGroup.map_scalar]
  apply congrArg (GeneralLinearGroup.scalar ι) ∘ Units.ext
  simp [FiniteAdeleRing.proj_apply]

/-- **The adjoint of an adelic matrix at a conjugate place.** For `x ∈ GL_n(𝔸_f)` and a finite
place `w`, the component at `conj w` of the inverse of the adjoint `x* = (conj x)ᵀ` is the inverse
transpose of the image of `x_w` under the isomorphism `σ : E_w ≃ E_{conj w}` extending the
conjugation of `E`: `((x*)⁻¹)_{conj w} = (σ(x_w)⁻¹)ᵀ`. For `x ∈ G_f`, where `(x*)⁻¹ = x`, this is
`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace`. -/
theorem _root_.IsDedekindDomain.FiniteAdeleRing.map_proj_conjPlace_star_inv (x : GL ι 𝔸ᶠ[E])
    (w : HeightOneSpectrum (𝓞 E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E w.conjPlace :
        _ →+* w.conjPlace.adicCompletion E) (star x)⁻¹ =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
          w.adicCompletion E →+* w.conjPlace.adicCompletion E)
        (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) x)) := by
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  rw [← star_inv, GeneralLinearGroup.coe_inverseTranspose, transpose_apply, ← map_inv, ← map_inv]
  simp only [GeneralLinearGroup.map_apply, RingHom.coe_coe, FiniteAdeleRing.proj_apply,
    Units.coe_star, star_apply]
  exact FiniteAdeleRing.star_apply_conjPlace _ w

/-- If `x ∈ GL_n(𝔸_f)` has component `1` at a finite place `w`, then `star x` has component `1` at
the conjugate place `conj w`. -/
theorem _root_.IsDedekindDomain.FiniteAdeleRing.map_proj_conjPlace_star_eq_one {x : GL ι 𝔸ᶠ[E]}
    {w : HeightOneSpectrum (𝓞 E)}
    (hx : GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) x = 1) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E w.conjPlace :
      _ →+* w.conjPlace.adicCompletion E) (star x) = 1 := by
  rw [← _root_.inv_inj, ← map_inv, FiniteAdeleRing.map_proj_conjPlace_star_inv, hx, map_one,
    map_one, inv_one]

/-- **Components at conjugate places.** For `g ∈ G_f` and a finite place `w` with conjugate
`conj w` (`conjPlace`), the component `g_{conj w}` is the inverse transpose of the image of `g_w`
under the isomorphism `σ : E_w ≃ E_{conj w}` extending the conjugation of `E`:
`g_{conj w} = (σ(g_w)⁻¹)ᵀ`. It is the case `(g*)⁻¹ = g` of
`IsDedekindDomain.FiniteAdeleRing.map_proj_conjPlace_star_inv`. -/
theorem finiteAdelicUnitaryGroup.proj_conjPlace (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι w.conjPlace g =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
          w.adicCompletion E →+* w.conjPlace.adicCompletion E)
        (finiteAdelicUnitaryGroup.proj E ι w g)) := by
  rw [proj_eq_map, proj_eq_map, ← FiniteAdeleRing.map_proj_conjPlace_star_inv,
    inv_eq_of_mul_eq_one_left (Unitary.mul_star_self_of_mem (mem_unitarySubgroup_iff.1 g.property))]

/-- **Components at conjugate places**, entrywise. For `g ∈ G_f` and a finite place `w` with
conjugate `conj w` (`conjPlace`), the entry `(i, j)` of the component `g_{conj w}` is the image of
the entry `(j, i)` of `(g_w)⁻¹` under the isomorphism `E_w ≃ E_{conj w}` extending the conjugation
of `E`. -/
theorem finiteAdelicUnitaryGroup.proj_conjPlace_apply (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) (i j : ι) :
    (finiteAdelicUnitaryGroup.proj E ι w.conjPlace g : Matrix ι ι (w.conjPlace.adicCompletion E))
        i j =
      adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w)
        ((↑(finiteAdelicUnitaryGroup.proj E ι w g)⁻¹ : Matrix ι ι (w.adicCompletion E)) j i) := by
  rw [proj_conjPlace, GeneralLinearGroup.coe_inverseTranspose, transpose_apply, ← map_inv,
    GeneralLinearGroup.map_apply, RingHom.coe_coe]

/-- **Integrality at conjugate places.** For `g ∈ G_f` and a finite place `w`, the component
`g_{conj w}` lies in `GL_n(𝒪_{conj w})` exactly when `g_w` lies in `GL_n(𝒪_w)`. -/
theorem finiteAdelicUnitaryGroup.proj_conjPlace_mem_range_iff (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι w.conjPlace g ∈
        (GeneralLinearGroup.map (n := ι) (w.conjPlace.adicCompletionIntegers E).subtype).range ↔
      finiteAdelicUnitaryGroup.proj E ι w g ∈
        (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  -- `ValuationSubring.subtype A` is by definition the inclusion of the subring `A.toSubring`.
  have h := GeneralLinearGroup.map_mem_range_map_subtype_iff (n := ι)
    (r := (w.adicCompletionIntegers E).toSubring)
    (s := (w.conjPlace.adicCompletionIntegers E).toSubring)
    (f := (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
      w.adicCompletion E →+* w.conjPlace.adicCompletion E))
    (fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff _)
    (g := finiteAdelicUnitaryGroup.proj E ι w g)
  rw [proj_conjPlace]
  exact (GeneralLinearGroup.inverseTranspose_mem_range_map_subtype_iff _).trans h

/-- An element of `G_f` has component `1` at `w.conjPlace` iff it has component `1` at `w`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.proj_conjPlace_eq_one_iff (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι w.conjPlace g = 1 ↔
      finiteAdelicUnitaryGroup.proj E ι w g = 1 := by
  have himp (u : HeightOneSpectrum (𝓞 E)) (h : proj E ι u g = 1) :
      proj E ι u.conjPlace g = 1 := by
    rw [proj_conjPlace, h, map_one, map_one]
  exact ⟨fun h ↦ conjPlace_conjPlace w ▸ himp w.conjPlace h, himp w⟩

/-- An element of `G_f` is determined by its components at the finite places. -/
theorem finiteAdelicUnitaryGroup.ext_proj {g h : finiteAdelicUnitaryGroup E ι}
    (H : ∀ w : HeightOneSpectrum (𝓞 E), proj E ι w g = proj E ι w h) : g = h :=
  Subtype.ext <| FiniteAdeleRing.generalLinearGroup_ext H

/-! ### The integral subgroup `K₀` -/

variable (E ι) in
/-- The subgroup `K₀ = G_f ∩ GL_n(Ô)` of the finite adelic unitary group: the elements that are
integral matrices with integral inverse. As the inverse of `g ∈ G_f` is its conjugate transpose,
these are the elements with integral entries (`mem_integralAdelicUnitaryGroup_iff`), and the
elements whose component at every finite place `w` lies in `GL_n(𝒪_w)`
(`mem_integralAdelicUnitaryGroup_iff_forall_place`). -/
def integralAdelicUnitaryGroup : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range.subgroupOf _

variable (E ι) in
/-- `K₀` is the trace on `G_f` of the image `GL_n(Ô)` of `integralGL`. -/
theorem integralAdelicUnitaryGroup_def :
    integralAdelicUnitaryGroup E ι =
      (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range.subgroupOf _ :=
  (rfl)

/-- `K₀ = G_f ∩ GL_n(Ô)`: an element of `G_f` lies in `K₀` exactly when it lies in `GL_n(Ô)`. -/
theorem mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralAdelicUnitaryGroup E ι ↔
      (g : GL ι 𝔸ᶠ[E]) ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range := by
  rw [integralAdelicUnitaryGroup_def, Subgroup.mem_subgroupOf]

/-- `K₀` consists of the elements of `G_f` with integral entries. -/
theorem mem_integralAdelicUnitaryGroup_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralAdelicUnitaryGroup E ι ↔
      ∀ i j,
        ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL,
    FiniteAdeleRing.mem_range_integralGL_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun i j ↦ ?_⟩⟩
  rw [coe_inv_eq_star_of_mem_unitarySubgroup g.property, star_apply,
    star_mem_integralAdeles_iff]
  exact h j i

/-- **`K₀` is the group of elements integral at every place**: `g ∈ G_f` lies in `K₀` exactly when
at every finite place `w` its component `g_w` lies in the image `GL_n(𝒪_w)` of the general linear
group over the local integers. -/
theorem mem_integralAdelicUnitaryGroup_iff_forall_place {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralAdelicUnitaryGroup E ι ↔ ∀ w : HeightOneSpectrum (𝓞 E),
      finiteAdelicUnitaryGroup.proj E ι w g ∈
        (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  rw [mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL,
    FiniteAdeleRing.mem_range_integralGL_iff_forall_place]
  simp only [finiteAdelicUnitaryGroup.proj_eq_map]

/-- The inclusion `integralGL : GL_n(Ô) → GL_n(𝔸_f)` commutes with conjugate transposition. -/
theorem integralGL_star (h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) :
    FiniteAdeleRing.integralGL E ι (star h) = star (FiniteAdeleRing.integralGL E ι h) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp only [FiniteAdeleRing.integralGL_apply, Units.coe_star, star_apply,
      coe_star_integralAdeles]

/-- The image of `h ∈ GL_n(Ô)` lies in `G_f` exactly when `h` is unitary for the conjugation of
`Ô`. -/
theorem integralGL_mem_finiteAdelicUnitaryGroup_iff
    {h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)} :
    FiniteAdeleRing.integralGL E ι h ∈ finiteAdelicUnitaryGroup E ι ↔
      h ∈ unitarySubgroup (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) := by
  simp only [mem_unitarySubgroup_iff, Unitary.mem_iff, ← integralGL_star, ← map_mul,
    (FiniteAdeleRing.integralGL_injective E ι).eq_iff' (map_one _)]

variable (E ι) in
/-- **`K₀` is the group of unitary matrices over `Ô`**: the inclusion
`integralGL : GL_n(Ô) → GL_n(𝔸_f)` restricts to an isomorphism from the unitary subgroup of
`GL_n(Ô)`, for the conjugation of `Ô`, onto `K₀`. -/
def integralAdelicUnitaryGroupEquiv :
    unitarySubgroup (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) ≃*
      integralAdelicUnitaryGroup E ι :=
  MulEquiv.ofBijective
    ((((FiniteAdeleRing.integralGL E ι).comp (unitarySubgroup _).subtype).codRestrict
        (finiteAdelicUnitaryGroup E ι) fun h ↦
          integralGL_mem_finiteAdelicUnitaryGroup_iff.2 h.property).codRestrict
      (integralAdelicUnitaryGroup E ι) fun h ↦
        mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.2 ⟨h, rfl⟩)
    ⟨fun h h' hh ↦ Subtype.ext <| FiniteAdeleRing.integralGL_injective E ι <|
        congrArg (fun g : integralAdelicUnitaryGroup E ι ↦ ((g : finiteAdelicUnitaryGroup E ι) :
          GL ι 𝔸ᶠ[E])) hh,
      fun g ↦ by
        obtain ⟨h, hh⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 g.property
        refine ⟨⟨h, integralGL_mem_finiteAdelicUnitaryGroup_iff.1
          (hh ▸ (g : finiteAdelicUnitaryGroup E ι).property)⟩, ?_⟩
        exact Subtype.ext (Subtype.ext hh)⟩

/-- The isomorphism from the unitary subgroup of `GL_n(Ô)` onto `K₀` is `integralGL`. -/
@[simp]
theorem coe_integralAdelicUnitaryGroupEquiv
    (h : unitarySubgroup (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))) :
    ((integralAdelicUnitaryGroupEquiv E ι h : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      FiniteAdeleRing.integralGL E ι h :=
  (rfl)

/-- The determinant of the image in `K₀` of a unitary matrix `h` over `Ô` is the image in
`𝔸_f^×` of the determinant of `h`. -/
theorem det_integralAdelicUnitaryGroupEquiv
    (h : unitarySubgroup (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))) :
    GeneralLinearGroup.det
        ((integralAdelicUnitaryGroupEquiv E ι h : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      Units.map ((FiniteAdeleRing.integralAdeles (𝓞 E) E).val.toRingHom : _ →* 𝔸ᶠ[E])
        (GeneralLinearGroup.det (h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))) := by
  rw [coe_integralAdelicUnitaryGroupEquiv, FiniteAdeleRing.det_integralGL]

namespace integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

/-- The action of `K₀` on the quotient of `G_f` by a subgroup `H`, by left multiplication.
Instance search can run out of time looking for it over a concrete CM field, so it is named here
for use as a local instance. -/
noncomputable abbrev mulActionQuotient (H : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    MulAction (integralAdelicUnitaryGroup E ι) (finiteAdelicUnitaryGroup E ι ⧸ H) :=
  inferInstance

/-- The determinant of `k ∈ K₀` is an everywhere-integral finite idele. -/
theorem det_mem_integralUnits (k : integralAdelicUnitaryGroup E ι) :
    GeneralLinearGroup.det ((k : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) ∈
      FiniteAdeleRing.integralUnits (𝓞 E) E := by
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  rw [det_integralAdelicUnitaryGroupEquiv, ← FiniteAdeleRing.range_units_map_val_eq_integralUnits]
  exact MonoidHom.mem_range.2 ⟨_, rfl⟩

variable (E ι) in
/-- The **integral component** `K₀ → GL_n(𝒪_w)` at a finite place `w`: read `g ∈ K₀` in
`GL_n(Ô)` via `integralAdelicUnitaryGroupEquiv`, then apply the entrywise projection
`FiniteAdeleRing.integralProj : Ô → 𝒪_w`. -/
def integralProj (w : HeightOneSpectrum (𝓞 E)) :
    integralAdelicUnitaryGroup E ι →* GL ι (w.adicCompletionIntegers E) :=
  (GeneralLinearGroup.map (FiniteAdeleRing.integralProj E w)).comp
    ((unitarySubgroup _).subtype.comp (integralAdelicUnitaryGroupEquiv E ι).symm.toMonoidHom)

/-- On a unitary matrix over the integral adeles, the integral component is obtained by mapping
its entries to the local integers. -/
@[simp]
theorem integralProj_integralAdelicUnitaryGroupEquiv (w : HeightOneSpectrum (𝓞 E))
    (a : unitarySubgroup (GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))) :
    integralProj E ι w (integralAdelicUnitaryGroupEquiv E ι a) =
      GeneralLinearGroup.map (FiniteAdeleRing.integralProj E w) (a : GL ι _) := by
  simp [integralProj]

/-- The entries of the integral component of `g ∈ K₀` at `w` are the entries of `g` at `w`. -/
@[simp]
theorem coe_integralProj_apply (w : HeightOneSpectrum (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) (i j : ι) :
    ((integralProj E ι w g : Matrix ι ι (w.adicCompletionIntegers E)) i j :
        w.adicCompletion E) =
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j w := by
  obtain ⟨h, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  simp [integralProj, FiniteAdeleRing.integralGL_apply, FiniteAdeleRing.coe_integralProj_apply]

/-- The integral component of `g ∈ K₀` at `w`, read in `GL_n(E_w)`, is the component `g_w`. -/
@[simp]
theorem map_subtype_integralProj (w : HeightOneSpectrum (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) :
    GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (integralProj E ι w g) =
      proj E ι w g :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply, ValuationSubring.coe_subtype, coe_integralProj_apply,
      proj_apply]

/-- The integral component of `g ∈ K₀` at `w` is the unique `k ∈ GL_n(𝒪_w)` whose image in
`GL_n(E_w)` is the component `g_w`. -/
theorem integralProj_eq_iff {w : HeightOneSpectrum (𝓞 E)} {g : integralAdelicUnitaryGroup E ι}
    {k : GL ι (w.adicCompletionIntegers E)} :
    integralProj E ι w g = k ↔
      proj E ι w g = GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k := by
  rw [← map_subtype_integralProj,
    (GeneralLinearGroup.map_injective Subtype.val_injective).eq_iff, eq_comm]

end integralAdelicUnitaryGroup

/-- For an integral adelic matrix `y ∈ (integralGL E ι).range` commuting with its adjoint `star y`,
the product `y * (star y)⁻¹` lies in `K₀`. -/
def integralAdelicUnitaryGroup.ofMulStarInv {y : GL ι 𝔸ᶠ[E]}
    (hy : y ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range)
    (hcomm : Commute y (star y)) : integralAdelicUnitaryGroup E ι :=
  letI : IsStarNormal y := ⟨hcomm.symm⟩
  ⟨⟨y * (star y)⁻¹, Unitary.mul_star_inv_mem y⟩, by
    obtain ⟨h, rfl⟩ := hy
    rw [mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL]
    exact ⟨h * (star h)⁻¹, by rw [map_mul, map_inv, integralGL_star]⟩⟩

/-- The underlying matrix in `GL_n(𝔸_f)` of `ofMulStarInv hy hcomm` is `y * (star y)⁻¹`. -/
@[simp]
theorem integralAdelicUnitaryGroup.coe_ofMulStarInv {y : GL ι 𝔸ᶠ[E]}
    (hy : y ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range)
    (hcomm : Commute y (star y)) :
    ((integralAdelicUnitaryGroup.ofMulStarInv hy hcomm : finiteAdelicUnitaryGroup E ι) :
        GL ι 𝔸ᶠ[E]) =
      y * (star y)⁻¹ :=
  (rfl)

/-- The component at `u` of `ofMulStarInv hy hcomm` is `y_u * (star y)_u⁻¹`. -/
@[simp]
theorem integralAdelicUnitaryGroup.proj_ofMulStarInv {y : GL ι 𝔸ᶠ[E]}
    (hy : y ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range)
    (hcomm : Commute y (star y)) (u : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι u (integralAdelicUnitaryGroup.ofMulStarInv hy hcomm) =
      GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E) y *
        (GeneralLinearGroup.map
          (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E) (star y))⁻¹ := by
  rw [finiteAdelicUnitaryGroup.proj_eq_map, coe_ofMulStarInv, map_mul, map_inv]

variable (E ι) in
/-- `K₀` is open in `G_f`: it is the preimage of `GL_n(Ô)`, which is open in `GL_n(𝔸_f)`. -/
theorem isOpen_integralAdelicUnitaryGroup :
    IsOpen (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι)) :=
  (FiniteAdeleRing.isOpenEmbedding_integralGL E ι).isOpen_range.preimage continuous_subtypeVal

variable (E ι) in
/-- `K₀` is compact: `G_f` is a closed subset of the matrices, and `K₀` is its intersection with
the compact set `M_n(Ô)`. -/
theorem isCompact_integralAdelicUnitaryGroup :
    IsCompact (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι)) := by
  have hM := (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix (m := ι) (n := ι)
  have he := unitaryGroupOf.isClosedEmbedding_val (A := (1 : Matrix ι ι 𝔸ᶠ[E])) isUnit_one
  rw [unitaryGroupOf_one] at he
  convert he.isCompact_preimage hM using 1
  ext g
  rw [Set.mem_preimage, Set.mem_matrix]
  exact mem_integralAdelicUnitaryGroup_iff

instance : CompactSpace (integralAdelicUnitaryGroup E ι) :=
  isCompact_iff_compactSpace.mp (isCompact_integralAdelicUnitaryGroup E ι)

/-- The finite adelic unitary group is locally compact, as its subgroup `K₀` is a compact
neighbourhood of `1`. -/
instance : LocallyCompactSpace (finiteAdelicUnitaryGroup E ι) :=
  (isCompact_integralAdelicUnitaryGroup E ι).locallyCompactSpace_of_mem_nhds_of_group
    ((isOpen_integralAdelicUnitaryGroup E ι).mem_nhds (one_mem _))

/-! ### Levels -/

/-- A **level** of the finite adelic unitary group `G_f` of a CM field: an open subgroup `K` of
`G_f` contained in `K₀ = G_f ∩ GL_n(Ô)`. -/
structure IsUnitaryLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Prop where
  /-- A level is contained in `K₀`. -/
  le_integralAdelicUnitaryGroup : K ≤ integralAdelicUnitaryGroup E ι
  /-- A level is open in `G_f`. -/
  isOpen : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))

variable (E ι) in
/-- `K₀` is a level, the largest one. -/
theorem isUnitaryLevel_integralAdelicUnitaryGroup :
    IsUnitaryLevel (integralAdelicUnitaryGroup E ι) :=
  ⟨le_rfl, isOpen_integralAdelicUnitaryGroup E ι⟩

namespace IsUnitaryLevel

variable {K K' : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- A level is closed in `G_f`, as an open subgroup. -/
theorem isClosed (hK : IsUnitaryLevel K) : IsClosed (K : Set (finiteAdelicUnitaryGroup E ι)) :=
  K.isClosed_of_isOpen hK.isOpen

/-- A level is compact, as a closed subset of the compact group `K₀`. -/
theorem isCompact (hK : IsUnitaryLevel K) : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) :=
  (isCompact_integralAdelicUnitaryGroup E ι).of_isClosed_subset hK.isClosed
    hK.le_integralAdelicUnitaryGroup

/-- A level has finite index in `K₀`: it is an open subgroup of a compact group. -/
theorem relIndex_ne_zero (hK : IsUnitaryLevel K) :
    K.relIndex (integralAdelicUnitaryGroup E ι) ≠ 0 := by
  have := Subgroup.quotient_finite_of_isOpen _
    (Subgroup.subgroupOf_isOpen (integralAdelicUnitaryGroup E ι) K hK.isOpen)
  exact Subgroup.index_ne_zero_of_finite

/-- The intersection of two levels is a level. -/
theorem inf (hK : IsUnitaryLevel K) (hK' : IsUnitaryLevel K') : IsUnitaryLevel (K ⊓ K') :=
  ⟨inf_le_left.trans hK.le_integralAdelicUnitaryGroup, hK.isOpen.inter hK'.isOpen⟩

/-- A subgroup of `K₀` containing a level is a level. -/
theorem mono (hK : IsUnitaryLevel K) (hKK' : K ≤ K') (hK' : K' ≤ integralAdelicUnitaryGroup E ι) :
    IsUnitaryLevel K' :=
  ⟨hK', Subgroup.isOpen_mono hKK' hK.isOpen⟩

end IsUnitaryLevel

end FiniteAdelicUnitaryGroup

/-! ### Entrywise maps and transport -/

section Transport

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] {ι : Type*} [Fintype ι] [DecidableEq ι]

open GlobalNumberFields

namespace finiteAdelicUnitaryGroup

section Map

variable (f : 𝔸ᶠ[K] →+* 𝔸ᶠ[L]) (hf : ∀ x, f (star x) = star (f x))

variable (ι) in
/-- The entrywise map `G_f(K) → G_f(L)` of a ring homomorphism `f : 𝔸_f(K) → 𝔸_f(L)` commuting
with complex conjugation. -/
def map : finiteAdelicUnitaryGroup K ι →* finiteAdelicUnitaryGroup L ι :=
  -- The identity-form case of `Matrix.unitaryGroupOf.map`, as `G_f = unitaryGroupOf 1`.
  ((MulEquiv.subgroupCongr (by rw [Matrix.map_one _ (map_zero f) (map_one f),
      Matrix.unitaryGroupOf_one])).toMonoidHom.comp (Matrix.unitaryGroupOf.map (A := 1) hf)).comp
    (MulEquiv.subgroupCongr Matrix.unitaryGroupOf_one.symm).toMonoidHom

/-- As an invertible matrix, `map ι f hf g` is `g` with `f` applied to its entries. -/
@[simp]
theorem coe_map (g : finiteAdelicUnitaryGroup K ι) :
    (map ι f hf g : GL ι 𝔸ᶠ[L]) = GeneralLinearGroup.map f (g : GL ι 𝔸ᶠ[K]) :=
  Matrix.unitaryGroupOf.coe_map hf _

variable {f hf} in
/-- The entrywise map of a continuous ring homomorphism is continuous. -/
theorem continuous_map (hc : Continuous f) : Continuous (map ι f hf) :=
  continuous_induced_rng.2 <| by simpa only [Function.comp_def, coe_map] using
    (Continuous.generalLinearGroup_map hc).comp continuous_subtypeVal

/-- The entrywise map of the identity is the identity. -/
@[simp]
theorem map_id : map ι (RingHom.id 𝔸ᶠ[K]) (fun _ ↦ rfl) = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

/-- The entrywise maps of `f` and then `f'` compose to the entrywise map of `f' ∘ f`. -/
@[simp]
theorem map_comp_map {M : Type*} [Field M] [NumberField M] [IsCMField M]
    (f' : 𝔸ᶠ[L] →+* 𝔸ᶠ[M]) (hf' : ∀ x, f' (star x) = star (f' x)) :
    (map ι f' hf').comp (map ι f hf) = map ι (f'.comp f) (fun x ↦ by simp [hf, hf']) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

/-- Under `unitarySubgroupUnitsEquiv`, the entrywise map is `Matrix.unitaryMap`. -/
theorem unitarySubgroupUnitsEquiv_map (g : finiteAdelicUnitaryGroup K ι) :
    unitarySubgroupUnitsEquiv (map ι f hf g) =
      Matrix.unitaryMap f hf (unitarySubgroupUnitsEquiv g) :=
  Subtype.ext <| Matrix.ext fun i j ↦ by simp

end Map

/-- The component at `w` of `g`, as a matrix, is the image of the unitary matrix of `g` under the
projection `FiniteAdeleRing.proj K w`. -/
theorem coe_proj_eq_mapMatrix (w : HeightOneSpectrum (𝓞 K)) (g : finiteAdelicUnitaryGroup K ι) :
    ((proj K ι w g : GL ι (w.adicCompletion K)) : Matrix ι ι (w.adicCompletion K)) =
      (FiniteAdeleRing.proj K w).toRingHom.mapMatrix
        (unitarySubgroupUnitsEquiv g : Matrix ι ι 𝔸ᶠ[K]) :=
  Matrix.ext fun i j ↦ by simp [proj_apply]

variable (ι) in
/-- Transport `G_f(K) ≃ G_f(L)` of the finite adelic unitary group along an isomorphism
`e : K ≃+* L` of CM fields, entry by entry through `finiteAdeleEquiv K L e`. -/
def mapEquiv (e : K ≃+* L) : finiteAdelicUnitaryGroup K ι ≃* finiteAdelicUnitaryGroup L ι :=
  MonoidHom.toMulEquiv
    (map ι (finiteAdeleEquiv K L e).toRingHom (RingEquiv.finiteAdeleEquiv_star e))
    (map ι (finiteAdeleEquiv L K e.symm).toRingHom (RingEquiv.finiteAdeleEquiv_star e.symm))
    (MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
      simp [← finiteAdeleEquiv_symm])
    (MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
      simp [← finiteAdeleEquiv_symm])

/-- As an invertible matrix, the transport of `g` along `e` is `g` with `finiteAdeleEquiv K L e`
applied to its entries. -/
@[simp]
theorem coe_mapEquiv (e : K ≃+* L) (g : finiteAdelicUnitaryGroup K ι) :
    (mapEquiv ι e g : GL ι 𝔸ᶠ[L]) =
      GeneralLinearGroup.map (finiteAdeleEquiv K L e : 𝔸ᶠ[K] →+* 𝔸ᶠ[L]) (g : GL ι 𝔸ᶠ[K]) :=
  coe_map _ _ _

/-- Transport along a field isomorphism is continuous. -/
theorem continuous_mapEquiv (e : K ≃+* L) : Continuous (mapEquiv ι e) :=
  continuous_map (continuous_finiteAdeleEquiv K L e)

/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : K ≃+* L) : (mapEquiv ι e).symm = mapEquiv ι e.symm :=
  (rfl)

variable (K ι) in
/-- Transport along the identity of `K` is the identity. -/
@[simp]
theorem mapEquiv_refl : mapEquiv ι (RingEquiv.refl K) = MulEquiv.refl _ :=
  MulEquiv.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem mapEquiv_trans {M : Type*} [Field M] [NumberField M] [IsCMField M] (e : K ≃+* L)
    (f : L ≃+* M) : (mapEquiv ι e).trans (mapEquiv ι f) = mapEquiv ι (e.trans f) :=
  MulEquiv.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simp [← RingEquiv.trans_apply]

/-- **Transport at a place.** If `e : K ≃+* L` carries the place `w` to `w'`, the component at
`w'` of the transport of `g` is the image of `g_w` under the isomorphism `K_w ≃ L_{w'}`
extending `e`. -/
theorem proj_mapEquiv (e : K ≃+* L) {w : HeightOneSpectrum (𝓞 K)} {w' : HeightOneSpectrum (𝓞 L)}
    (hw : ∀ x, w'.valuation L (e x) = w.valuation K x) (g : finiteAdelicUnitaryGroup K ι) :
    proj L ι w' (mapEquiv ι e g) =
      GeneralLinearGroup.map (adicCompletionCongr w w' e hw : _ →+* w'.adicCompletion L)
        (proj K ι w g) :=
  GeneralLinearGroup.ext fun i j ↦ by
    simp only [proj_apply, coe_mapEquiv, GeneralLinearGroup.map_apply, RingHom.coe_coe]
    exact finiteAdeleEquiv_apply_eq_adicCompletionCongr e hw _

/-- Transport along a field isomorphism preserves the integral subgroup `K₀`. -/
@[simp]
theorem mapEquiv_mem_integralAdelicUnitaryGroup_iff (e : K ≃+* L)
    {g : finiteAdelicUnitaryGroup K ι} :
    mapEquiv ι e g ∈ integralAdelicUnitaryGroup L ι ↔ g ∈ integralAdelicUnitaryGroup K ι := by
  simp [mem_integralAdelicUnitaryGroup_iff]

end finiteAdelicUnitaryGroup

end Transport

/-! ### The adelic unitary group of a sign vector -/

section InfiniteAdelicUnitaryGroup

variable (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- The archimedean adelic unitary group `G_∞(s) = U(diag s)(E_∞)` of a CM field `E` and a sign
vector `s`: the invertible matrices `g` over the infinite adeles with `g* diag(s) g = diag(s)`. As
conjugation acts within each infinite completion `E_w`, it is the product over the infinite places
`w` of the unitary groups `U(diag s)(E_w) ≅ U(p, n - p)`, `p` being the number of signs `+1`. -/
abbrev infiniteAdelicUnitaryGroup (s : ι → ℤˣ) : Subgroup (GL ι (InfiniteAdeleRing E)) :=
  unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))

variable {E} in
/-- `G_∞(1) = U(1_n)(E_∞)` is the unitary subgroup of `GL_n(E_∞)`. -/
theorem infiniteAdelicUnitaryGroup_one :
    infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ) = unitarySubgroup (GL ι (InfiniteAdeleRing E)) := by
  rw [← unitaryGroupOf_one]; exact congrArg unitaryGroupOf (by simp)

variable {E} in
/-- `G_∞(-s) = G_∞(s)`: negating the signs negates the form `diag(s)`. -/
@[simp]
theorem infiniteAdelicUnitaryGroup_neg (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E (-s) = infiniteAdelicUnitaryGroup E s := by
  simp only [infiniteAdelicUnitaryGroup, Pi.neg_apply, Units.val_neg, Int.cast_neg,
    ← diagonal_neg, unitaryGroupOf_neg]

/-- The isomorphism of topological groups `G_∞(s) ≃ₜ* G_∞(-s)`, `x ↦ x⁻`, keeping the matrices. -/
def infiniteAdelicUnitaryGroup.negEquiv (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E (-s) where
  __ := MulEquiv.subgroupCongr (infiniteAdelicUnitaryGroup_neg s).symm
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

variable {E}

/-- `x⁻` has the matrix of `x`. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_negEquiv {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E s) :
    (infiniteAdelicUnitaryGroup.negEquiv E s x : GL ι (InfiniteAdeleRing E)) = x :=
  (rfl)

/-- The inverse of `x ↦ x⁻` keeps the matrices. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_negEquiv_symm {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E (-s)) :
    ((infiniteAdelicUnitaryGroup.negEquiv E s).symm x : GL ι (InfiniteAdeleRing E)) = x :=
  (rfl)

/-- The isomorphism `G_∞(s) ≃ₜ* G_∞(s')`, `x ↦ x⁻`, keeping the matrices, for signs `s'` equal
to `-s`: `infiniteAdelicUnitaryGroup.negEquiv` read along `hs`. It serves where `s'` is not
syntactically `-s`. -/
def infiniteAdelicUnitaryGroup.negEquivOfEq {s s' : ι → ℤˣ} (hs : s' = -s) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E s' := by
  subst hs
  exact infiniteAdelicUnitaryGroup.negEquiv E s

/-- Along `rfl`, `negEquivOfEq` is `negEquiv`. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.negEquivOfEq_rfl {s : ι → ℤˣ} :
    infiniteAdelicUnitaryGroup.negEquivOfEq (rfl : -s = -s) =
      infiniteAdelicUnitaryGroup.negEquiv E s :=
  (rfl)

/-- `x⁻` has the matrix of `x`. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_negEquivOfEq {s s' : ι → ℤˣ} (hs : s' = -s)
    (x : infiniteAdelicUnitaryGroup E s) :
    (infiniteAdelicUnitaryGroup.negEquivOfEq hs x : GL ι (InfiniteAdeleRing E)) = x := by
  subst hs
  rfl

/-- The inverse of `x ↦ x⁻` keeps the matrix. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_negEquivOfEq_symm {s s' : ι → ℤˣ} (hs : s' = -s)
    (x : infiniteAdelicUnitaryGroup E s') :
    ((infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm x : GL ι (InfiniteAdeleRing E)) = x := by
  subst hs
  rfl

end InfiniteAdelicUnitaryGroup

section AdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The **adelic unitary group** `G(s) = G_∞(s) × G_f` of a CM field `E` and a sign vector `s`,
inside `GL_n(E_∞) × GL_n(𝔸_f) ≅ GL_n(𝔸)`: the adelic matrices preserving the form that is
`diag(s)` at every infinite place and `1_n` at every finite place. `Subgroup.prodEquiv`
identifies it with the product of `G_∞(s)` and `G_f`. -/
abbrev adelicUnitaryGroup (s : ι → ℤˣ) : Subgroup (GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) :=
  (infiniteAdelicUnitaryGroup E s).prod (finiteAdelicUnitaryGroup E ι)

/-- The finite component `G(s) → G_f`, `(g_∞, g_f) ↦ g_f`. -/
def adelicUnitaryGroup.finitePart (s : ι → ℤˣ) :
    adelicUnitaryGroup E s →* finiteAdelicUnitaryGroup E ι :=
  ((MonoidHom.snd _ _).comp (adelicUnitaryGroup E s).subtype).codRestrict _
    fun g ↦ g.property.2

/-- The embedding `G_f → G(s)`, `g ↦ (1, g)`. -/
def adelicUnitaryGroup.ofFinite (s : ι → ℤˣ) :
    finiteAdelicUnitaryGroup E ι →* adelicUnitaryGroup E s :=
  ((MonoidHom.inr _ _).comp (finiteAdelicUnitaryGroup E ι).subtype).codRestrict _
    fun g ↦ ⟨one_mem _, g.property⟩

/-- The archimedean component `G(s) → G_∞(s)`, `(g_∞, g_f) ↦ g_∞`. -/
def adelicUnitaryGroup.infinitePart (s : ι → ℤˣ) :
    adelicUnitaryGroup E s →* infiniteAdelicUnitaryGroup E s :=
  ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype).codRestrict _
    fun g ↦ g.property.1

/-- The embedding `G_∞(s) → G(s)`, `g ↦ (g, 1)`. -/
def adelicUnitaryGroup.ofInfinite (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* adelicUnitaryGroup E s :=
  ((MonoidHom.inl _ _).comp (infiniteAdelicUnitaryGroup E s).subtype).codRestrict _
    fun g ↦ ⟨g.property, one_mem _⟩

variable {E} in
/-- `G(-s) = G(s)`: negating the signs keeps the adelic unitary group. -/
@[simp]
theorem adelicUnitaryGroup_neg (s : ι → ℤˣ) :
    adelicUnitaryGroup E (-s) = adelicUnitaryGroup E s := by
  rw [adelicUnitaryGroup, adelicUnitaryGroup, infiniteAdelicUnitaryGroup_neg]

/-- The isomorphism of topological groups `G(s) ≃ₜ* G(-s)`, `g ↦ g⁻`, keeping the matrices. -/
def adelicUnitaryGroup.negEquiv (s : ι → ℤˣ) :
    adelicUnitaryGroup E s ≃ₜ* adelicUnitaryGroup E (-s) where
  __ := MulEquiv.subgroupCongr (adelicUnitaryGroup_neg s).symm
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

variable {E}

/-- `g⁻` has the matrices of `g`. -/
@[simp]
theorem adelicUnitaryGroup.coe_negEquiv {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    (adelicUnitaryGroup.negEquiv E s g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = g :=
  (rfl)

/-- The inverse of `g ↦ g⁻` keeps the matrices. -/
@[simp]
theorem adelicUnitaryGroup.coe_negEquiv_symm {s : ι → ℤˣ} (g : adelicUnitaryGroup E (-s)) :
    ((adelicUnitaryGroup.negEquiv E s).symm g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = g :=
  (rfl)

/-- The isomorphism `G(s) ≃ₜ* G(s')`, `g ↦ g⁻`, keeping the matrices, for signs `s'` equal to
`-s`: `adelicUnitaryGroup.negEquiv` read along `hs`. -/
def adelicUnitaryGroup.negEquivOfEq {s s' : ι → ℤˣ} (hs : s' = -s) :
    adelicUnitaryGroup E s ≃ₜ* adelicUnitaryGroup E s' := by
  subst hs
  exact adelicUnitaryGroup.negEquiv E s

/-- Along `rfl`, `negEquivOfEq` is `negEquiv`. -/
@[simp]
theorem adelicUnitaryGroup.negEquivOfEq_rfl {s : ι → ℤˣ} :
    adelicUnitaryGroup.negEquivOfEq (rfl : -s = -s) = adelicUnitaryGroup.negEquiv E s :=
  (rfl)

/-- `g⁻` has the matrices of `g`. -/
@[simp]
theorem adelicUnitaryGroup.coe_negEquivOfEq {s s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s) :
    (adelicUnitaryGroup.negEquivOfEq hs g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = g := by
  subst hs
  rfl

/-- The inverse of `g ↦ g⁻` keeps the matrices. -/
@[simp]
theorem adelicUnitaryGroup.coe_negEquivOfEq_symm {s s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s') :
    ((adelicUnitaryGroup.negEquivOfEq hs).symm g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      g := by
  subst hs
  rfl

/-- The inverse of `G(-s) ≃ₜ* G(s)`, `g ↦ g⁻`, is `G(s) ≃ₜ* G(-s)`, `g ↦ g⁻`. -/
@[simp]
theorem adelicUnitaryGroup.symm_negEquivOfEq_neg_neg {s : ι → ℤˣ} :
    (adelicUnitaryGroup.negEquivOfEq (E := E) (neg_neg s).symm).symm =
      adelicUnitaryGroup.negEquiv E s :=
  ContinuousMulEquiv.ext fun g ↦ Subtype.ext <|
    (adelicUnitaryGroup.coe_negEquivOfEq_symm _ g).trans (adelicUnitaryGroup.coe_negEquiv g).symm

/-- The finite component of `g ∈ G(s)` is `g_f`. -/
@[simp]
theorem adelicUnitaryGroup.coe_finitePart {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) =
      (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 :=
  (rfl)

/-- The embedding of `G_f` in `G(s)` is `g ↦ (1, g)`. -/
@[simp]
theorem adelicUnitaryGroup.coe_ofFinite {s : ι → ℤˣ} (g : finiteAdelicUnitaryGroup E ι) :
    (adelicUnitaryGroup.ofFinite E s g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      (1, (g : GL ι 𝔸ᶠ[E])) :=
  (rfl)

/-- The finite component of `(1, g)` is `g`. -/
@[simp]
theorem adelicUnitaryGroup.finitePart_ofFinite {s : ι → ℤˣ} (g : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofFinite E s g) = g :=
  (rfl)

/-- The archimedean component of `g ∈ G(s)` is `g_∞`. -/
@[simp]
theorem adelicUnitaryGroup.coe_infinitePart {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    (adelicUnitaryGroup.infinitePart E s g : GL ι (InfiniteAdeleRing E)) =
      (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :=
  (rfl)

/-- The embedding of `G_∞(s)` in `G(s)` is `g ↦ (g, 1)`. -/
@[simp]
theorem adelicUnitaryGroup.coe_ofInfinite {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    (adelicUnitaryGroup.ofInfinite E s g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      ((g : GL ι (InfiniteAdeleRing E)), 1) :=
  (rfl)

/-- The archimedean component of `(g, 1)` is `g`. -/
@[simp]
theorem adelicUnitaryGroup.infinitePart_ofInfinite {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.infinitePart E s (adelicUnitaryGroup.ofInfinite E s g) = g :=
  (rfl)

/-- The archimedean component of `(1, g)` is `1`. -/
@[simp]
theorem adelicUnitaryGroup.infinitePart_ofFinite {s : ι → ℤˣ} (g : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.infinitePart E s (adelicUnitaryGroup.ofFinite E s g) = 1 :=
  (rfl)

/-- The finite component of `(g, 1)` is `1`. -/
@[simp]
theorem adelicUnitaryGroup.finitePart_ofInfinite {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofInfinite E s g) = 1 :=
  (rfl)

/-- The archimedean component `G(s) → G_∞(s)` is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_infinitePart (s : ι → ℤˣ) :
    Continuous (adelicUnitaryGroup.infinitePart E s) :=
  continuous_induced_rng.2 (continuous_fst.comp continuous_subtypeVal)

/-- The embedding `G_∞(s) → G(s)`, `g ↦ (g, 1)`, is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_ofInfinite (s : ι → ℤˣ) :
    Continuous (adelicUnitaryGroup.ofInfinite E s) :=
  continuous_induced_rng.2 (continuous_subtypeVal.prodMk continuous_const)

/-- The finite component `G(s) → G_f` is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_finitePart (s : ι → ℤˣ) :
    Continuous (adelicUnitaryGroup.finitePart E s) :=
  continuous_induced_rng.2 (continuous_snd.comp continuous_subtypeVal)

/-- The embedding `G_f → G(s)`, `g ↦ (1, g)`, is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_ofFinite (s : ι → ℤˣ) :
    Continuous (adelicUnitaryGroup.ofFinite E s) :=
  continuous_induced_rng.2 (continuous_const.prodMk continuous_subtypeVal)

/-- The archimedean component of `g⁻` is `(g_∞)⁻`. -/
@[simp]
theorem adelicUnitaryGroup.infinitePart_negEquiv {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.infinitePart E (-s) (adelicUnitaryGroup.negEquiv E s g) =
      infiniteAdelicUnitaryGroup.negEquiv E s (adelicUnitaryGroup.infinitePart E s g) :=
  Subtype.ext (by simp)

/-- The finite component of `g⁻` is that of `g`. -/
@[simp]
theorem adelicUnitaryGroup.finitePart_negEquiv {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.finitePart E (-s) (adelicUnitaryGroup.negEquiv E s g) =
      adelicUnitaryGroup.finitePart E s g :=
  Subtype.ext (by simp)

/-- The archimedean component of the inverse image of `g` under `g ↦ g⁻` is the inverse image of
`g_∞` under `x ↦ x⁻`. -/
@[simp]
theorem adelicUnitaryGroup.infinitePart_negEquiv_symm {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E (-s)) :
    adelicUnitaryGroup.infinitePart E s ((adelicUnitaryGroup.negEquiv E s).symm g) =
      (infiniteAdelicUnitaryGroup.negEquiv E s).symm (adelicUnitaryGroup.infinitePart E (-s) g) :=
  Subtype.ext (by simp)

/-- The finite component of the inverse image of `g` under `g ↦ g⁻` is that of `g`. -/
@[simp]
theorem adelicUnitaryGroup.finitePart_negEquiv_symm {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E (-s)) :
    adelicUnitaryGroup.finitePart E s ((adelicUnitaryGroup.negEquiv E s).symm g) =
      adelicUnitaryGroup.finitePart E (-s) g :=
  Subtype.ext (by simp)

/-- `(x, 1)⁻ = (x⁻, 1)` for `x ∈ G_∞(s)`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_ofInfinite {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.negEquiv E s (adelicUnitaryGroup.ofInfinite E s x) =
      adelicUnitaryGroup.ofInfinite E (-s) (infiniteAdelicUnitaryGroup.negEquiv E s x) :=
  Subtype.ext (by simp)

/-- The inverse image of `(x, 1)` under `g ↦ g⁻` is that of `x` under `x ↦ x⁻`, for
`x ∈ G_∞(-s)`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_symm_ofInfinite {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E (-s)) :
    (adelicUnitaryGroup.negEquiv E s).symm (adelicUnitaryGroup.ofInfinite E (-s) x) =
      adelicUnitaryGroup.ofInfinite E s ((infiniteAdelicUnitaryGroup.negEquiv E s).symm x) :=
  Subtype.ext (by simp)

/-- `(1, k)⁻ = (1, k)` for `k ∈ G_f`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_ofFinite {s : ι → ℤˣ} (k : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.negEquiv E s (adelicUnitaryGroup.ofFinite E s k) =
      adelicUnitaryGroup.ofFinite E (-s) k :=
  Subtype.ext (by simp)

/-- `(1, k)` in `G(s)` is the inverse image of `(1, k)` in `G(-s)`, for `k ∈ G_f`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_symm_ofFinite {s : ι → ℤˣ}
    (k : finiteAdelicUnitaryGroup E ι) :
    (adelicUnitaryGroup.negEquiv E s).symm (adelicUnitaryGroup.ofFinite E (-s) k) =
      adelicUnitaryGroup.ofFinite E s k := by
  rw [ContinuousMulEquiv.symm_apply_eq, adelicUnitaryGroup.negEquiv_ofFinite]

/-- The archimedean component of `g⁻` is `(g_∞)⁻`, for signs `s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.infinitePart_negEquivOfEq {s s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.infinitePart E s' (adelicUnitaryGroup.negEquivOfEq hs g) =
      infiniteAdelicUnitaryGroup.negEquivOfEq hs (adelicUnitaryGroup.infinitePart E s g) :=
  Subtype.ext (by simp)

/-- The finite component of `g⁻` is that of `g`, for signs `s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.finitePart_negEquivOfEq {s s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.finitePart E s' (adelicUnitaryGroup.negEquivOfEq hs g) =
      adelicUnitaryGroup.finitePart E s g :=
  Subtype.ext (by simp)

/-- The archimedean component of the inverse image of `g` under `g ↦ g⁻` is the inverse image of
`g_∞` under `x ↦ x⁻`, for signs `s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.infinitePart_negEquivOfEq_symm {s s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s') :
    adelicUnitaryGroup.infinitePart E s ((adelicUnitaryGroup.negEquivOfEq hs).symm g) =
      (infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm (adelicUnitaryGroup.infinitePart E s' g) :=
  Subtype.ext (by simp)

/-- The finite component of the inverse image of `g` under `g ↦ g⁻` is that of `g`, for signs
`s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.finitePart_negEquivOfEq_symm {s s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s') :
    adelicUnitaryGroup.finitePart E s ((adelicUnitaryGroup.negEquivOfEq hs).symm g) =
      adelicUnitaryGroup.finitePart E s' g :=
  Subtype.ext (by simp)

/-- `(x, 1)⁻ = (x⁻, 1)` for `x ∈ G_∞(s)`, for signs `s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.negEquivOfEq_ofInfinite {s s' : ι → ℤˣ} (hs : s' = -s)
    (x : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.negEquivOfEq hs (adelicUnitaryGroup.ofInfinite E s x) =
      adelicUnitaryGroup.ofInfinite E s' (infiniteAdelicUnitaryGroup.negEquivOfEq hs x) :=
  Subtype.ext (by simp)

/-- The inverse image of `(x, 1)` under `g ↦ g⁻` is that of `x` under `x ↦ x⁻`, for
`x ∈ G_∞(s')` and signs `s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.negEquivOfEq_symm_ofInfinite {s s' : ι → ℤˣ} (hs : s' = -s)
    (x : infiniteAdelicUnitaryGroup E s') :
    (adelicUnitaryGroup.negEquivOfEq hs).symm (adelicUnitaryGroup.ofInfinite E s' x) =
      adelicUnitaryGroup.ofInfinite E s ((infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm x) :=
  Subtype.ext (by simp)

/-- `(1, k)⁻ = (1, k)` for `k ∈ G_f`, for signs `s'` equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.negEquivOfEq_ofFinite {s s' : ι → ℤˣ} (hs : s' = -s)
    (k : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.negEquivOfEq hs (adelicUnitaryGroup.ofFinite E s k) =
      adelicUnitaryGroup.ofFinite E s' k :=
  Subtype.ext (by simp)

/-- `(1, k)` in `G(s)` is the inverse image of `(1, k)` in `G(s')`, for `k ∈ G_f` and signs `s'`
equal to `-s`. -/
@[simp]
theorem adelicUnitaryGroup.negEquivOfEq_symm_ofFinite {s s' : ι → ℤˣ} (hs : s' = -s)
    (k : finiteAdelicUnitaryGroup E ι) :
    (adelicUnitaryGroup.negEquivOfEq hs).symm (adelicUnitaryGroup.ofFinite E s' k) =
      adelicUnitaryGroup.ofFinite E s k := by
  rw [ContinuousMulEquiv.symm_apply_eq, adelicUnitaryGroup.negEquivOfEq_ofFinite]

/-- In `G(s) = G_∞(s) × G_f`, the archimedean and the finite factors commute:
`(z, 1) (1, a) = (1, a) (z, 1)`. -/
theorem adelicUnitaryGroup.ofInfinite_mul_ofFinite {s : ι → ℤˣ}
    (z : infiniteAdelicUnitaryGroup E s) (a : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.ofInfinite E s z * adelicUnitaryGroup.ofFinite E s a =
      adelicUnitaryGroup.ofFinite E s a * adelicUnitaryGroup.ofInfinite E s z :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

/-- Every element of `G(s) = G_∞(s) × G_f` is the product of its finite and archimedean
parts. -/
theorem adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g) *
      adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s g) = g :=
  Subtype.ext <| Prod.ext (by simp [adelicUnitaryGroup.coe_ofFinite,
    adelicUnitaryGroup.coe_ofInfinite, adelicUnitaryGroup.coe_infinitePart])
    (by simp [adelicUnitaryGroup.coe_ofFinite, adelicUnitaryGroup.coe_ofInfinite,
      adelicUnitaryGroup.coe_finitePart])

/-- Moving a point `x` of `G(s)` past `(z, 1)`: `x (z, 1) = (z, 1) (z⁻¹ x_∞ z, 1) (1, x_f)`. -/
theorem adelicUnitaryGroup.mul_ofInfinite_eq {s : ι → ℤˣ} (x : adelicUnitaryGroup E s)
    (z : infiniteAdelicUnitaryGroup E s) :
    x * adelicUnitaryGroup.ofInfinite E s z =
      adelicUnitaryGroup.ofInfinite E s z *
        adelicUnitaryGroup.ofInfinite E s (z⁻¹ * adelicUnitaryGroup.infinitePart E s x * z) *
          adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s x) := by
  conv_lhs => rw [← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart x]
  simp only [map_mul, map_inv, mul_assoc, ← adelicUnitaryGroup.ofInfinite_mul_ofFinite,
    mul_inv_cancel_left]

/-- Embedding the product of `g_∞` and `h ∈ G_∞(s)` into `G(s)` factors through `g` and the
inverse of its finite part: `(g_∞ h, 1) = g (h, 1) (1, g_f)⁻¹`. -/
theorem adelicUnitaryGroup.ofInfinite_infinitePart_mul {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E s) (h : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s g * h) =
      g * adelicUnitaryGroup.ofInfinite E s h *
        adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹ :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

/-- Embedding the product of `g_f` and `k ∈ G_f` into `G(s)` factors through `g` and the inverse
of its archimedean part: `(1, g_f k) = g (1, k) (g_∞⁻¹, 1)`. -/
theorem adelicUnitaryGroup.ofFinite_finitePart_mul {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E s) (k : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g * k) =
      g * adelicUnitaryGroup.ofFinite E s k *
        adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s g)⁻¹ :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

/-- The element of `G(s)` defined by a pair `(M, N)` of matrices over the infinite and the finite
adeles preserving the forms, `M* diag(s) M = diag(s)` and `N* N = 1`: such matrices are
invertible. -/
def adelicUnitaryGroup.ofMatrix {s : ι → ℤˣ} (M : Matrix ι ι (InfiniteAdeleRing E))
    (hM : star M * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M =
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)))
    (N : Matrix ι ι 𝔸ᶠ[E]) (hN : star N * N = 1) : adelicUnitaryGroup E s :=
  have hN' : star N * 1 * N = 1 := by rwa [Matrix.mul_one]
  ⟨((unitaryGroupOf.ofMatrix (isUnit_diagonal_intCast_units s) M hM : GL ι _),
      (unitaryGroupOf.ofMatrix isUnit_one N hN' : GL ι _)),
    (unitaryGroupOf.ofMatrix _ M hM).property,
    unitaryGroupOf_one.le (unitaryGroupOf.ofMatrix _ N hN').property⟩

/-- The archimedean component of `adelicUnitaryGroup.ofMatrix M hM N hN` is `M`. -/
@[simp]
theorem adelicUnitaryGroup.val_fst_ofMatrix {s : ι → ℤˣ} (M : Matrix ι ι (InfiniteAdeleRing E))
    (hM : star M * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M =
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)))
    (N : Matrix ι ι 𝔸ᶠ[E]) (hN : star N * N = 1) :
    (((adelicUnitaryGroup.ofMatrix M hM N hN : adelicUnitaryGroup E s) :
      GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) = M :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The finite component of `adelicUnitaryGroup.ofMatrix M hM N hN` is `N`. -/
@[simp]
theorem adelicUnitaryGroup.val_snd_ofMatrix {s : ι → ℤˣ} (M : Matrix ι ι (InfiniteAdeleRing E))
    (hM : star M * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M =
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)))
    (N : Matrix ι ι 𝔸ᶠ[E]) (hN : star N * N = 1) :
    (((adelicUnitaryGroup.ofMatrix M hM N hN : adelicUnitaryGroup E s) :
      GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) = N :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- **The adelic matrices preserving the form are the elements of `G(s)`.** A pair `(M, N)` of
matrices over the infinite and the finite adeles is the adelic matrix of an element of `G(s)`
exactly when `M* diag(s) M = diag(s)` and `N* N = 1`; in particular such matrices are invertible,
and the element is `adelicUnitaryGroup.ofMatrix M hM N hN`. -/
theorem exists_mem_adelicUnitaryGroup_iff {s : ι → ℤˣ} {M : Matrix ι ι (InfiniteAdeleRing E)}
    {N : Matrix ι ι 𝔸ᶠ[E]} :
    (∃ g ∈ adelicUnitaryGroup E s,
        (g.1 : Matrix ι ι (InfiniteAdeleRing E)) = M ∧ (g.2 : Matrix ι ι 𝔸ᶠ[E]) = N) ↔
      star M * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M =
          diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) ∧
        star N * N = 1 := by
  refine ⟨?_, fun ⟨hM, hN⟩ ↦ ?_⟩
  · rintro ⟨g, ⟨hg₁, hg₂⟩, rfl, rfl⟩
    exact ⟨mem_unitaryGroupOf_iff.1 hg₁,
      mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg₂)⟩
  · exact ⟨adelicUnitaryGroup.ofMatrix M hM N hN, (adelicUnitaryGroup.ofMatrix M hM N hN).property,
      adelicUnitaryGroup.val_fst_ofMatrix M hM N hN, adelicUnitaryGroup.val_snd_ofMatrix M hM N hN⟩

end AdelicUnitaryGroup

end TauCeti
