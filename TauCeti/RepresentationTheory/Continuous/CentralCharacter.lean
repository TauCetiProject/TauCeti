/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Coinduced

/-!
# Continuous functions with a fixed central character

Let `π` be a continuous representation of a topological group `G` on `V`, let `Z` be a central
subgroup of `G` and `c : Z →* R` a character. The vectors on which `Z` acts through `c` form the
weight space `(π.restrict Z.subtype).toRepresentation.weightSpace c`. It is closed when `V` is
Hausdorff (`ContRepresentation.isClosed_toRepresentation_weightSpace`), and, `Z` being central,
it is stable under `G`.
So `G` acts on it continuously: `ContRepresentation.centralWeightSubrepresentation`.

The main example is the space of continuous functions with a fixed central character. For a
compact open subgroup `H` of a `p`-adic reductive group with centre `Z_H = H ∩ Z`, and a
character `δ` of `Z_H`, Dospinescu, Paškūnas and Schraen consider

`C_δ(H, L) = {f ∈ C(H, L) : f (z h) = δ(z)⁻¹ f(h) for z ∈ Z_H, h ∈ H}`,

with `H` acting by left translation `(g f)(h) = f(g⁻¹ h)`, so that `z ∈ Z_H` acts by `δ(z)`. It is
the central weight subrepresentation of Mathlib's `ContRepresentation.coind₁` of the trivial
representation on `L`, for the character `δ`
(`ContRepresentation.mem_toRepresentation_weightSpace_restrict_coind₁_trivial_iff`).

More generally, for a continuous representation `π` of `G` on `V`, `π.coind₁` acts on `C(G, V)`
by `(g F)(x) = π g (F (g⁻¹ x))`. The untwisting `F ↦ (x ↦ π x⁻¹ (F x))` is an equivalence of
`π.coind₁` with the coinduction of the trivial representation on `V`
(`ContRepresentation.coind₁EquivTrivial`), and every equivalence of continuous representations
restricts to the central weight subrepresentations (`ContRepresentation.Equiv.centralWeight`).
If `Z` acts on `V` by scalars `ψ`, the weight space of `π.coind₁` for `ψ * c` is the weight space
of the trivial coinduction for `c`
(`ContRepresentation.toRepresentation_weightSpace_restrict_coind₁_mul`); for
`ψ * c = 1` this says that the functions with `F (z x) = ψ(z) • F x`, with the diagonal action,
are the `Z`-invariant functions of `π.coind₁`.

The projection formula in the form `(π.coind₁)^Z ≅ C(G ⧸ Z, V)`, for any normal subgroup `Z` with
proper quotient map and any `π` with jointly continuous action map, is
`ContRepresentation.invariantsCoind₁EquivQuotient`, in the file on coinduced representations: the
untwisting is an equivalence of representations of `G ⧸ Z` from the `Z`-invariant functions of
`π.coind₁`, with their diagonal action, to the functions on `G ⧸ Z` with left translation. Take
`G = H`, `Z = Z_H` and `V = T*`, for `T` a finite-dimensional representation of `H` on which `Z_H`
acts through `δ`, so that `Z_H` acts on `T*` by `ψ = δ⁻¹`. Combined with
`ContRepresentation.toRepresentation_weightSpace_restrict_coind₁_mul`, this gives a
continuous linear isomorphism
`C_δ(H, T*) ≃L C(H ⧸ Z_H, T*)` (`ContRepresentation.weightSpaceCoind₁EquivQuotient`); it
carries no group action, and the equivariant statement, for the diagonal action of `π.coind₁` on
`C_δ(H, T*)` rather than left translation, is `ContRepresentation.invariantsCoind₁EquivQuotient`.
This removes the central character in the density argument for algebraic vectors in `C_δ(H, L)`.
The further identifications of `C(H, T*)` with `C(H, L) ⊗ T*` and of `C(H ⧸ Z_H, T*)` with
`C(H ⧸ Z_H, L)^{dim T}`, which turn this into the form `C_δ(H, L) ⊗ T* ≅ C(H ⧸ Z_H, L)^{dim T}`
used in the source, are not formalized here.

## Main definitions

* `ContRepresentation.centralWeightSubrepresentation`: the action of `G` on the vectors on which
  a central subgroup `Z` acts through a character.
* `ContRepresentation.Equiv.centralWeight`: an equivalence of continuous representations,
  restricted to central weight subrepresentations.
* `ContRepresentation.weightSpaceCoind₁EquivQuotient`: for a scalar central action on `V`, the
  projection formula as a continuous linear isomorphism `C_δ(G, V) ≃L C(G ⧸ Z, V)`.

## Main results

* `ContRepresentation.isClosed_toRepresentation_weightSpace`: weight spaces of a Hausdorff space are
  closed, hence complete if the space is
  (`ContRepresentation.completeSpace_toRepresentation_weightSpace`).
* `ContRepresentation.invariants_eq_toRepresentation_weightSpace_one`:
  the invariants are the weight space of the trivial character.
* `ContRepresentation.mem_toRepresentation_weightSpace_restrict_coind₁_trivial_iff`:
  membership in `C_δ(G, V)`.
* `ContRepresentation.toRepresentation_weightSpace_restrict_coind₁_mul`:
  a scalar central action on `V` shifts the character.

## References

* G. Dospinescu, V. Paškūnas and B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7: the paragraph before Corollary 7.8 (p. 43) for `C_δ`, and the
  proofs of Corollaries 7.7–7.8 for the projection formula.
* G. Böckle, A. Iyengar and V. Paškūnas, *On local Galois deformation rings*, Forum Math. Pi 11
  (2023), proof of Lemma 6.7.
-/

public section

open Representation Topology

namespace ContRepresentation

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V]

section Monoid

variable {G : Type*} [Monoid G]

/-- The vectors on which a continuous representation acts through a character form a closed
subspace. -/
theorem isClosed_toRepresentation_weightSpace [T2Space V] [ContinuousConstSMul R V]
    (π : ContRepresentation R G V) (c : G →* R) :
    IsClosed (π.toRepresentation.weightSpace c : Set V) := by
  have : (π.toRepresentation.weightSpace c : Set V) = ⋂ g, {v | π g v = c g • v} := by
    ext v
    simp
  rw [this]
  exact isClosed_iInter fun g ↦ isClosed_eq (π g).continuous (continuous_const_smul _)

/-- The vectors of a complete Hausdorff space on which a continuous representation acts through a
character form a complete space. -/
instance completeSpace_toRepresentation_weightSpace {V : Type*} [AddCommGroup V] [Module R V]
    [UniformSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousConstSMul R V]
    [CompleteSpace V] (π : ContRepresentation R G V) (c : G →* R) :
    CompleteSpace (π.toRepresentation.weightSpace c) :=
  (π.isClosed_toRepresentation_weightSpace c).completeSpace_coe

-- Not `@[simp]`: for a group, `simp` rewrites the right-hand side to
-- `π.toRepresentation.invariants` by `Representation.weightSpace_one`, which is not syntactically
-- `π.invariants`.
/-- The invariants of a continuous representation are the vectors on which it acts through the
trivial character. -/
theorem invariants_eq_toRepresentation_weightSpace_one (π : ContRepresentation R G V) :
    π.invariants = π.toRepresentation.weightSpace 1 :=
  SetLike.ext fun _ ↦ by simp [mem_invariants]

variable {W : Type*} [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {ρ : ContRepresentation R G V} {σ : ContRepresentation R G W} {H : Type*} [Monoid H]

/-- An equivalence of continuous representations carries the vectors on which `H` acts through a
character, via `f : H →* G`, to the vectors on which it acts through the same character. -/
theorem Equiv.apply_mem_toRepresentation_weightSpace_restrict_iff (e : ρ.Equiv σ) (f : H →* G)
    (c : H →* R) (v : V) :
    e v ∈ (σ.restrict f).toRepresentation.weightSpace c ↔
      v ∈ (ρ.restrict f).toRepresentation.weightSpace c :=
  Representation.Equiv.apply_mem_weightSpace_iff <|
    .mk (e.toContinuousLinearEquiv : V ≃ₗ[R] W) fun h ↦
      LinearMap.ext fun w ↦ ContinuousLinearMap.ext_iff.mp (e.isIntertwining (f h)) w

/-- An equivalence of continuous representations maps the weight space of `H`, acting via
`f : H →* G`, onto the weight space for the same character. -/
theorem Equiv.map_toRepresentation_weightSpace_restrict (e : ρ.Equiv σ) (f : H →* G) (c : H →* R) :
    ((ρ.restrict f).toRepresentation.weightSpace c).map
        (e.toContinuousLinearEquiv : V →ₗ[R] W) =
      (σ.restrict f).toRepresentation.weightSpace c := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (e.apply_mem_toRepresentation_weightSpace_restrict_iff f c v).mpr hv
  · exact (e.apply_mem_toRepresentation_weightSpace_restrict_iff f c (e.symm w)).mp
      (by rwa [e.apply_symm_apply])

end Monoid

variable {G : Type*} [Group G]

section WeightSpace

variable {Z : Subgroup G}

/-- The vectors on which a central subgroup acts through a character are stable under the whole
group. -/
theorem apply_mem_toRepresentation_weightSpace_restrict_subtype (π : ContRepresentation R G V)
    (hZ : Z ≤ Subgroup.center G) (c : Z →* R) (g : G) {v : V}
    (hv : v ∈ (π.restrict Z.subtype).toRepresentation.weightSpace c) :
    π g v ∈ (π.restrict Z.subtype).toRepresentation.weightSpace c :=
  map_mem_weightSpace_of_commute (a := (π g : V →ₗ[R] V)) hv fun z ↦ LinearMap.ext fun w ↦ by
    simp only [mul_apply_eq_comp, toRepresentation_apply, restrict_apply_apply,
      Subgroup.subtype_apply, ContinuousLinearMap.coe_coe]
    rw [apply_apply, apply_apply, Subgroup.mem_center_iff.mp (hZ z.property) g]

/-- The action of `G` on the vectors on which a central subgroup `Z` acts through the character
`c`. For the coinduction `(trivial R G V).coind₁` and `c = δ` this is the space `C_δ(G, V)` of
continuous functions with `f (z x) = δ(z)⁻¹ • f x`, with left translation. -/
def centralWeightSubrepresentation (π : ContRepresentation R G V) (hZ : Z ≤ Subgroup.center G)
    (c : Z →* R) :
    ContRepresentation R G ((π.restrict Z.subtype).toRepresentation.weightSpace c) :=
  π.subrepresentation _ fun g _ hv ↦
    apply_mem_toRepresentation_weightSpace_restrict_subtype π hZ c g hv

/-- The central weight subrepresentation is the restriction of `π` to a weight space. -/
theorem centralWeightSubrepresentation_eq_subrepresentation (π : ContRepresentation R G V)
    (hZ : Z ≤ Subgroup.center G) (c : Z →* R) :
    π.centralWeightSubrepresentation hZ c = π.subrepresentation _ fun g _ hv ↦
      apply_mem_toRepresentation_weightSpace_restrict_subtype π hZ c g hv :=
  (rfl)

variable {π : ContRepresentation R G V} {hZ : Z ≤ Subgroup.center G} {c : Z →* R}

/-- The central weight subrepresentation acts by the ambient action. -/
@[simp]
theorem coe_centralWeightSubrepresentation_apply (g : G)
    (v : (π.restrict Z.subtype).toRepresentation.weightSpace c) :
    ((π.centralWeightSubrepresentation hZ c g v : _) : V) = π g v := by
  simp [centralWeightSubrepresentation]

/-- The central subgroup `Z` acts on its weight subrepresentation through the character `c`. -/
@[simp]
theorem centralWeightSubrepresentation_apply_subtype (z : Z)
    (v : (π.restrict Z.subtype).toRepresentation.weightSpace c) :
    π.centralWeightSubrepresentation hZ c z v = c z • v := by
  ext
  simpa using mem_weightSpace.mp v.property z

end WeightSpace

section Equiv

variable {W : Type*} [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {ρ : ContRepresentation R G V} {σ : ContRepresentation R G W} {Z : Subgroup G}

/-- An equivalence of continuous representations restricts to an equivalence of the
subrepresentations on which a central subgroup acts through a given character. -/
def Equiv.centralWeight (e : ρ.Equiv σ) (hZ : Z ≤ Subgroup.center G) (c : Z →* R) :
    (ρ.centralWeightSubrepresentation hZ c).Equiv (σ.centralWeightSubrepresentation hZ c) :=
  .mk (e.toContinuousLinearEquiv.ofSubmodules _ _
    (e.map_toRepresentation_weightSpace_restrict Z.subtype c))
    fun g ↦ by
      ext v
      simpa using congr($(e.isIntertwining g) (v : V))

/-- The restricted equivalence is the original one on the underlying vectors. -/
@[simp]
theorem Equiv.coe_centralWeight_apply (e : ρ.Equiv σ) (hZ : Z ≤ Subgroup.center G) (c : Z →* R)
    (v : (ρ.restrict Z.subtype).toRepresentation.weightSpace c) :
    ((e.centralWeight hZ c v : _) : W) = e v :=
  (rfl)

/-- The inverse of the restricted equivalence is the original inverse on the underlying vectors. -/
@[simp]
theorem Equiv.coe_centralWeight_symm_apply (e : ρ.Equiv σ) (hZ : Z ≤ Subgroup.center G)
    (c : Z →* R) (w : (σ.restrict Z.subtype).toRepresentation.weightSpace c) :
    (((e.centralWeight hZ c).symm w : _) : V) = e.symm w :=
  (rfl)

end Equiv

section Coinduction

variable [TopologicalSpace R] [ContinuousSMul R V] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} {π : ContRepresentation R G V}

/-- A function lies in the weight space of `π.coind₁` for a central character `c` when
`π z (F (z⁻¹ x)) = c z • F x` for all `z` and `x`. -/
theorem mem_toRepresentation_weightSpace_restrict_coind₁_iff (c : Z →* R) (F : C(G, V)) :
    F ∈ (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace c ↔
      ∀ (z : Z) (x : G), π z (F ((z : G)⁻¹ * x)) = c z • F x := by
  simp only [mem_weightSpace, toRepresentation_apply, restrict_apply_apply,
    Subgroup.subtype_apply, ContinuousMap.ext_iff, coind₁_apply_apply, _root_.smul_apply]

/-- **The space `C_δ(G, V)`.** A function lies in the weight space of the coinduction of the trivial
representation for a character `δ` of a subgroup `Z` exactly when `F (z x) = δ(z⁻¹) • F x`, that
is, `F (z x) = δ(z)⁻¹ • F x`. -/
theorem mem_toRepresentation_weightSpace_restrict_coind₁_trivial_iff (δ : Z →* R) (F : C(G, V)) :
    F ∈ ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace δ ↔
      ∀ (z : Z) (x : G), F (z * x) = δ z⁻¹ • F x := by
  rw [mem_toRepresentation_weightSpace_restrict_coind₁_iff]
  simp only [trivial_apply]
  refine ⟨fun h z x ↦ ?_, fun h z x ↦ ?_⟩
  · simpa using h z⁻¹ x
  · simpa using h z⁻¹ x

/-- **A scalar central action shifts the character.** If `Z` acts on `V` by the scalars `ψ`, the
weight space of `π.coind₁` for the character `ψ * c` is the weight space of the coinduction of the
trivial representation for `c`, the space `C_δ(G, V)` for `δ = c`. For `ψ * c = 1` the left side
consists of the `Z`-invariant functions of `π.coind₁`, so this identifies the functions with
`F (z x) = ψ(z) • F x`, with the diagonal action of `π.coind₁`, with those `Z`-invariants. -/
theorem toRepresentation_weightSpace_restrict_coind₁_mul {ψ : Z →* R}
    (hψ : ∀ (z : Z) (v : V), π z v = ψ z • v)
    (c : Z →* R) :
    (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace (ψ * c) =
      ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace c := by
  ext F
  rw [mem_toRepresentation_weightSpace_restrict_coind₁_iff,
      mem_toRepresentation_weightSpace_restrict_coind₁_iff]
  simp only [hψ, trivial_apply, mul_apply, mul_smul]
  -- both sides differ by the scalar `ψ z`, a unit since `z` is
  exact forall₂_congr fun z x ↦ ((Group.isUnit z).map ψ).smul_left_cancel

variable [Z.Normal] {hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)}
  {hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2}

variable (π) in
/-- **The projection formula for `C_δ`.** Let `Z` act on `V` by scalars `ψ`, and let `ψ * δ = 1`.
The weight space of the trivial coinduction for `δ`, the space `C_δ(G, V)`, consists of the
`Z`-invariant functions of `π.coind₁`
(`ContRepresentation.toRepresentation_weightSpace_restrict_coind₁_mul`), and
untwisting by `π` identifies it with `C(G ⧸ Z, V)`. This is a continuous linear isomorphism and
carries no group action; the equivariant statement, for the diagonal action of `π.coind₁` on these
`Z`-invariants (not left translation) and left translation on `C(G ⧸ Z, V)`, is the equivalence of
representations `ContRepresentation.invariantsCoind₁EquivQuotient`. For `V = T*`, with `T` of
central character `δ`, so that `ψ = δ⁻¹`, this is `C_δ(G, T*) ≃L C(G ⧸ Z, T*)`
(Dospinescu–Paškūnas–Schraen, proofs of Corollaries 7.7–7.8). -/
noncomputable def weightSpaceCoind₁EquivQuotient (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2)
    (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) {ψ δ : Z →* R}
    (hψ : ∀ (z : Z) (v : V), π z v = ψ z • v) (hδ : ψ * δ = 1) :
    ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace δ ≃L[R]
      C(G ⧸ Z, V) :=
  (ContinuousLinearEquiv.ofEq _ _ (by
      rw [← toRepresentation_weightSpace_restrict_coind₁_mul hψ, hδ,
        invariants_eq_toRepresentation_weightSpace_one])).trans
    (π.invariantsCoind₁EquivQuotient hπ hq).toContinuousLinearEquiv

variable {ψ δ : Z →* R} {hψ : ∀ (z : Z) (v : V), π z v = ψ z • v} {hδ : ψ * δ = 1}

/-- The projection formula for `C_δ` sends `F` to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`. -/
@[simp]
theorem weightSpaceCoind₁EquivQuotient_apply_mk
    (F : ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace δ) (x : G) :
    π.weightSpaceCoind₁EquivQuotient hπ hq hψ hδ F (x : G ⧸ Z) = π x⁻¹ ((F : C(G, V)) x) := by
  rw [weightSpaceCoind₁EquivQuotient, ContinuousLinearEquiv.trans_apply]
  -- `ContinuousLinearEquiv.ofEq` does not change the underlying function
  exact invariantsCoind₁EquivQuotient_apply_mk _ x

/-- The inverse of the projection formula for `C_δ` sends a function `f` on `G ⧸ Z` to the
function `x ↦ π x (f x)` in `C_δ(G, V)`. -/
@[simp]
theorem coe_weightSpaceCoind₁EquivQuotient_symm_apply (f : C(G ⧸ Z, V)) (x : G) :
    ((π.weightSpaceCoind₁EquivQuotient hπ hq hψ hδ).symm f : C(G, V)) x = π x (f x) := by
  have h := congr($((π.weightSpaceCoind₁EquivQuotient hπ hq hψ hδ).apply_symm_apply f)
    (x : G ⧸ Z))
  rw [weightSpaceCoind₁EquivQuotient_apply_mk] at h
  rw [← h, apply_inv_apply]

end Coinduction

end ContRepresentation
