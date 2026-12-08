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
public import TauCeti.Topology.ContinuousMap.Precomp
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Continuous functions with a fixed central character

Let `π` be a continuous representation of a topological group `G` on `V`, let `Z` be a central
subgroup of `G` and `c : Z →* R` a character. The vectors on which `Z` acts through `c` form the
weight space `(π.restrict Z.subtype).toRepresentation.weightSpace c`. It is closed when `V` is
Hausdorff (`ContRepresentation.isClosed_weightSpace`), and, `Z` being central, it is stable under
`G`. So `G` acts on it continuously: `ContRepresentation.centralWeightSubrepresentation`.

The main example is the space of continuous functions with a fixed central character. For a
compact open subgroup `H` of a `p`-adic reductive group with centre `Z_H = H ∩ Z`, and a
character `δ` of `Z_H`, Dospinescu, Paškūnas and Schraen consider

`C_δ(H, L) = {f ∈ C(H, L) : f (z h) = δ(z)⁻¹ f(h) for z ∈ Z_H, h ∈ H}`,

with `H` acting by left translation `(g f)(h) = f(g⁻¹ h)`, so that `z ∈ Z_H` acts by `δ(z)`. It is
the central weight subrepresentation of Mathlib's `ContRepresentation.coind₁` of the trivial
representation on `L`, for the character `δ`
(`ContRepresentation.mem_weightSpace_restrict_coind₁_trivial_iff`).

More generally, for a continuous representation `π` of `G` on `V`, `π.coind₁` acts on `C(G, V)`
by `(g F)(x) = π g (F (g⁻¹ x))`; for finite-dimensional `V` it is `C(G, L) ⊗ V` with the diagonal
action. Twisting by `π` itself, `F ↦ (x ↦ π x⁻¹ (F x))`, is an equivalence of `π.coind₁` with the
coinduction of the trivial representation on `V` (`ContRepresentation.coind₁EquivTrivial`), and it
restricts to every central weight subrepresentation (`ContRepresentation.Equiv.centralWeight`).
If `Z` acts on `V` by scalars `ψ`, the weight space of `π.coind₁` for `ψ * c` is the weight space
of the trivial coinduction for `c` (`ContRepresentation.weightSpace_restrict_coind₁_mul`). Finally,
the functions invariant under a normal subgroup `Z` are the continuous functions on `G ⧸ Z` when
the quotient map is proper, for instance when `G` is compact and `Z` closed
(`ContRepresentation.continuousMapQuotientEquiv`).

Together these give the projection formula `C_δ(H, L) ⊗ T* ≅ C(H ⧸ Z_H, L) ⊗ T*`, for `T` a
finite-dimensional representation of `H` on which `Z_H` acts through `δ`: with `V = T*` and
`ψ = δ⁻¹`, the space `C_δ(H, T*)` is the weight space of `π.coind₁` for the trivial character, the
untwisting carries it, with its diagonal action, onto the `Z_H`-invariant functions with left
translation, and these are `C(H ⧸ Z_H, T*)`
(`ContRepresentation.weightSpaceCoind₁EquivQuotient`). This removes the central character in the
density argument for algebraic vectors in `C_δ(H, L)`.

## Main definitions

* `ContRepresentation.centralWeightSubrepresentation`: the action of `G` on the vectors on which
  a central subgroup `Z` acts through a character.
* `ContRepresentation.Equiv.centralWeight`: an equivalence of continuous representations,
  restricted to central weight subrepresentations.
* `ContRepresentation.coind₁EquivTrivial`: the untwisting `π.coind₁ ≃ (trivial R G V).coind₁`.
* `ContRepresentation.continuousMapQuotientEquiv`: the `Z`-invariant functions in `C(G, V)` are
  `C(G ⧸ Z, V)`.
* `ContRepresentation.weightSpaceCoind₁EquivQuotient`: the projection formula, identifying the
  `Z`-invariant functions of `π.coind₁` with `C(G ⧸ Z, V)`.

## Main results

* `ContRepresentation.isClosed_weightSpace`: weight spaces are closed.
* `ContRepresentation.mem_weightSpace_restrict_coind₁_trivial_iff`: membership in `C_δ(G, V)`.
* `ContRepresentation.weightSpace_restrict_coind₁_mul`: a scalar central action on `V` shifts the
  character.
* `ContRepresentation.weightSpaceCoind₁EquivQuotient_centralWeightSubrepresentation`: the
  projection formula intertwines the diagonal action with left translation.

## References

* G. Dospinescu, V. Paškūnas and B. Schraen, *Gelfand–Kirillov dimension and the p-adic
  Jacquet–Langlands correspondence*, J. reine angew. Math. 801 (2023), §7.
* G. Böckle, A. Iyengar and V. Paškūnas, *On local Galois deformation rings*, Forum Math. Pi 11
  (2023), proof of Lemma 6.7.
-/

public section

open Representation Topology

namespace ContRepresentation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]

section WeightSpace

/-- The vectors on which a continuous representation acts through a character form a closed
subspace. -/
theorem isClosed_weightSpace [T2Space V] [ContinuousConstSMul R V]
    (π : ContRepresentation R G V) (c : G →* R) :
    IsClosed (π.toRepresentation.weightSpace c : Set V) := by
  have : (π.toRepresentation.weightSpace c : Set V) = ⋂ g, {v | π g v = c g • v} := by
    ext v
    simp
  rw [this]
  exact isClosed_iInter fun g ↦ isClosed_eq (π g).continuous (continuous_const_smul _)

variable {Z : Subgroup G}

/-- The vectors on which a central subgroup acts through a character are stable under the whole
group. -/
theorem apply_mem_weightSpace_restrict_subtype (π : ContRepresentation R G V)
    (hZ : Z ≤ Subgroup.center G) (c : Z →* R) (g : G) {v : V}
    (hv : v ∈ (π.restrict Z.subtype).toRepresentation.weightSpace c) :
    π g v ∈ (π.restrict Z.subtype).toRepresentation.weightSpace c := by
  rw [mem_weightSpace] at hv ⊢
  intro z
  have hv' : π z v = c z • v := by simpa using hv z
  have hzg : (z : G) * g = g * z := (Subgroup.mem_center_iff.mp (hZ z.property) g).symm
  simp only [toRepresentation_apply, restrict_apply_apply, Subgroup.subtype_apply]
  rw [apply_apply, hzg, ← apply_apply, hv', map_smul]

/-- The action of `G` on the vectors on which a central subgroup `Z` acts through the character
`c`. For the coinduction `(trivial R G V).coind₁` and `c = δ` this is the space `C_δ(G, V)` of
continuous functions with `f (z x) = δ(z)⁻¹ • f x`, with left translation. -/
def centralWeightSubrepresentation (π : ContRepresentation R G V) (hZ : Z ≤ Subgroup.center G)
    (c : Z →* R) :
    ContRepresentation R G ((π.restrict Z.subtype).toRepresentation.weightSpace c) :=
  π.subrepresentation _ fun g _ hv ↦ apply_mem_weightSpace_restrict_subtype π hZ c g hv

variable {π : ContRepresentation R G V} {hZ : Z ≤ Subgroup.center G} {c : Z →* R}

/-- The central weight subrepresentation acts by the ambient action. -/
@[simp]
theorem coe_centralWeightSubrepresentation_apply (g : G)
    (v : (π.restrict Z.subtype).toRepresentation.weightSpace c) :
    ((π.centralWeightSubrepresentation hZ c g v : _) : V) = π g v := by
  simp [centralWeightSubrepresentation]

/-- The central subgroup `Z` acts on its weight subrepresentation through the character `c`. -/
theorem centralWeightSubrepresentation_apply_subtype (z : Z)
    (v : (π.restrict Z.subtype).toRepresentation.weightSpace c) :
    π.centralWeightSubrepresentation hZ c z v = c z • v := by
  ext
  simpa using mem_weightSpace.mp v.property z

end WeightSpace

section Equiv

variable {W : Type*} [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {ρ : ContRepresentation R G V} {σ : ContRepresentation R G W} {Z : Subgroup G}

/-- An equivalence of continuous representations carries the vectors on which a subgroup acts
through a character to the vectors on which it acts through the same character. -/
theorem Equiv.apply_mem_weightSpace_restrict_iff (e : ρ.Equiv σ) (c : Z →* R) (v : V) :
    e v ∈ (σ.restrict Z.subtype).toRepresentation.weightSpace c ↔
      v ∈ (ρ.restrict Z.subtype).toRepresentation.weightSpace c := by
  have he (g : G) (v : V) : σ g (e v) = e (ρ g v) := congr($(e.isIntertwining g) v).symm
  simp only [mem_weightSpace, toRepresentation_apply, restrict_apply_apply,
    Subgroup.subtype_apply, he]
  refine forall_congr' fun z ↦ ?_
  rw [← map_smul e]
  exact e.toContinuousLinearEquiv.injective.eq_iff

/-- An equivalence of continuous representations maps the weight space of a subgroup onto the
weight space for the same character. -/
theorem Equiv.map_weightSpace_restrict (e : ρ.Equiv σ) (c : Z →* R) :
    ((ρ.restrict Z.subtype).toRepresentation.weightSpace c).map
        (e.toContinuousLinearEquiv : V →ₗ[R] W) =
      (σ.restrict Z.subtype).toRepresentation.weightSpace c := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (e.apply_mem_weightSpace_restrict_iff c v).mpr hv
  · exact (e.apply_mem_weightSpace_restrict_iff c (e.symm w)).mp (by rwa [e.apply_symm_apply])

/-- An equivalence of continuous representations restricts to an equivalence of the
subrepresentations on which a central subgroup acts through a given character. -/
def Equiv.centralWeight (e : ρ.Equiv σ) (hZ : Z ≤ Subgroup.center G) (c : Z →* R) :
    (ρ.centralWeightSubrepresentation hZ c).Equiv (σ.centralWeightSubrepresentation hZ c) :=
  .mk (e.toContinuousLinearEquiv.ofSubmodules _ _ (e.map_weightSpace_restrict c)) fun g ↦ by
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
  {Z : Subgroup G}

/-- **Untwisting the coinduction.** If the action map `G × V → V` of `π` is jointly continuous,
twisting by `π` itself, `F ↦ (x ↦ π x⁻¹ (F x))`, is an equivalence of `π.coind₁`, on which `g`
acts by `F ↦ (x ↦ π g (F (g⁻¹ x)))`, with the coinduction of the trivial representation, on which
`g` acts by left translation. -/
def coind₁EquivTrivial (π : ContRepresentation R G V)
    (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2) :
    π.coind₁.Equiv (trivial R G V).coind₁ :=
  (coindEquivCoind₁ π hπ).symm.trans (coindEquivCoind₁ (trivial R G V) (by simpa using
    continuous_snd))

variable {π : ContRepresentation R G V} {hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2}

/-- The untwisting evaluates to `π x⁻¹ (F x)` at `x`. -/
@[simp]
theorem coind₁EquivTrivial_apply_apply (F : C(G, V)) (x : G) :
    π.coind₁EquivTrivial hπ F x = π x⁻¹ (F x) := by
  rw [coind₁EquivTrivial, Equiv.trans_apply]
  simp [coindLEquivCoind₁, coindEquivCoind₁, ← ContinuousLinearEquiv.coe_symm_toLinearEquiv]

/-- The inverse of the untwisting evaluates to `π x (F x)` at `x`. -/
@[simp]
theorem coind₁EquivTrivial_symm_apply_apply (F : C(G, V)) (x : G) :
    (π.coind₁EquivTrivial hπ).symm F x = π x (F x) := by
  have h := congr($((π.coind₁EquivTrivial hπ).apply_symm_apply F) x)
  rw [coind₁EquivTrivial_apply_apply] at h
  rw [← h, apply_inv_apply]

/-- A function lies in the weight space of `π.coind₁` for a central character `c` when
`π z (F (z⁻¹ x)) = c z • F x` for all `z` and `x`. -/
theorem mem_weightSpace_restrict_coind₁_iff (c : Z →* R) (F : C(G, V)) :
    F ∈ (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace c ↔
      ∀ (z : Z) (x : G), π z (F ((z : G)⁻¹ * x)) = c z • F x := by
  simp only [mem_weightSpace, toRepresentation_apply, restrict_apply_apply,
    Subgroup.subtype_apply, ContinuousMap.ext_iff, coind₁_apply_apply, ContinuousMap.smul_apply]

/-- **The space `C_δ(G, V)`.** A function lies in the weight space of the coinduction of the trivial
representation for a character `δ` of a subgroup `Z` exactly when `F (z x) = δ(z⁻¹) • F x`, that
is, `F (z x) = δ(z)⁻¹ • F x`. -/
theorem mem_weightSpace_restrict_coind₁_trivial_iff (δ : Z →* R) (F : C(G, V)) :
    F ∈ ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace δ ↔
      ∀ (z : Z) (x : G), F (z * x) = δ z⁻¹ • F x := by
  rw [mem_weightSpace_restrict_coind₁_iff]
  simp only [trivial_apply]
  refine ⟨fun h z x ↦ ?_, fun h z x ↦ ?_⟩
  · simpa using h z⁻¹ x
  · simpa using h z⁻¹ x

/-- **A scalar central action shifts the character.** If `Z` acts on `V` by the scalars `ψ`, the
weight space of `π.coind₁` for the character `ψ * c` is the weight space of the coinduction of the
trivial representation for `c`. For `ψ * c = 1` this identifies `C_c(G, V)`, with the diagonal
action of `π.coind₁`, with the `Z`-invariant functions of `π.coind₁`. -/
theorem weightSpace_restrict_coind₁_mul {ψ : Z →* R} (hψ : ∀ (z : Z) (v : V), π z v = ψ z • v)
    (c : Z →* R) :
    (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace (ψ * c) =
      ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace c := by
  ext F
  rw [mem_weightSpace_restrict_coind₁_iff, mem_weightSpace_restrict_coind₁_iff]
  simp only [hψ, trivial_apply, MonoidHom.mul_apply, mul_smul]
  refine forall₂_congr fun z x ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hu : ψ z⁻¹ * ψ z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [← one_smul R (F _), ← hu, mul_smul, h, ← mul_smul, hu, one_smul]

variable (R) in
/-- The functions invariant under left translation by a normal subgroup `Z` are the continuous
functions on `G ⧸ Z`, when the quotient map is proper, for instance when `G` is compact and `Z`
is closed. The equivalence is precomposition with the quotient map. -/
noncomputable def continuousMapQuotientEquiv [Z.Normal]
    (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) :
    C(G ⧸ Z, V) ≃L[R] ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace 1 :=
  let q : C(G, G ⧸ Z) := ⟨QuotientGroup.mk, continuous_quot_mk⟩
  have hsurj : Function.Surjective q := QuotientGroup.mk_surjective
  have hmem (f : C(G ⧸ Z, V)) :
      f.comp q ∈ ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace 1 := by
    rw [mem_weightSpace_restrict_coind₁_trivial_iff]
    intro z x
    have hzx : (QuotientGroup.mk ((z : G) * x) : G ⧸ Z) = QuotientGroup.mk x :=
      QuotientGroup.eq.mpr (by
        simpa [mul_assoc] using ‹Z.Normal›.conj_mem _ (inv_mem z.property) x⁻¹)
    simp only [ContinuousMap.comp_apply, q, MonoidHom.one_apply, one_smul]
    exact congrArg f hzx
  have hfac (F : ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace 1) :
      Function.FactorsThrough (F : C(G, V)) q := by
    intro a b hab
    have hab' : a⁻¹ * b ∈ Z := QuotientGroup.eq.mp hab
    have h := (mem_weightSpace_restrict_coind₁_trivial_iff 1 (F : C(G, V))).mp F.property
      ⟨a * (a⁻¹ * b) * a⁻¹, ‹Z.Normal›.conj_mem _ hab' a⟩ a
    simp only [MonoidHom.one_apply, one_smul] at h
    rw [← h]
    congr 1
    simp [mul_assoc]
  { toFun f := ⟨f.comp q, hmem f⟩
    invFun F := (ContinuousMap.homeomorphFactorsThrough q hq hsurj).symm ⟨F, hfac F⟩
    map_add' f g := rfl
    map_smul' r f := rfl
    left_inv f := by
      apply ContinuousMap.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := hsurj y
      exact ContinuousMap.homeomorphFactorsThrough_symm_apply_comp q hq hsurj _ x
    right_inv F := by
      ext x
      exact ContinuousMap.homeomorphFactorsThrough_symm_apply_comp q hq hsurj _ x
    continuous_toFun := continuous_induced_rng.2 (ContinuousMap.continuous_precomp q)
    continuous_invFun := (ContinuousMap.homeomorphFactorsThrough q hq hsurj).symm.continuous.comp
      (continuous_induced_rng.2 continuous_subtypeVal) }

variable [Z.Normal] {hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)}

/-- The function on `G` attached to a function on `G ⧸ Z` is its composite with the quotient
map. -/
@[simp]
theorem coe_continuousMapQuotientEquiv_apply (f : C(G ⧸ Z, V)) (x : G) :
    ((continuousMapQuotientEquiv R hq f : C(G, V)) : G → V) x = f x :=
  (rfl)

/-- The function on `G ⧸ Z` attached to a `Z`-invariant function on `G` takes its values. -/
@[simp]
theorem continuousMapQuotientEquiv_symm_apply_mk
    (F : ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace 1) (x : G) :
    (continuousMapQuotientEquiv R hq).symm F (x : G ⧸ Z) = (F : C(G, V)) x := by
  have h := congrArg
    (fun F' : ((trivial R G V).coind₁.restrict Z.subtype).toRepresentation.weightSpace 1 ↦
      (F' : C(G, V)) x)
    ((continuousMapQuotientEquiv R hq).apply_symm_apply F)
  rwa [coe_continuousMapQuotientEquiv_apply] at h

/-- The identification of `C(G ⧸ Z, V)` with the `Z`-invariant functions intertwines left
translation on `G ⧸ Z` with left translation on `G`. -/
theorem continuousMapQuotientEquiv_comp_smul (hZ : Z ≤ Subgroup.center G) (g : G)
    (f : C(G ⧸ Z, V)) :
    continuousMapQuotientEquiv R hq (f.comp ⟨(g⁻¹ • ·), continuous_const_smul _⟩) =
      (trivial R G V).coind₁.centralWeightSubrepresentation hZ 1 g
        (continuousMapQuotientEquiv R hq f) := by
  ext x
  simp

/-- **The projection formula.** Let `Z` be a central subgroup of `G` acting on `V` through the
scalars `ψ`. By `ContRepresentation.weightSpace_restrict_coind₁_mul`, the `Z`-invariant functions
of `π.coind₁` are the space `C_c(G, V)` of functions with `F (z x) = c(z)⁻¹ • F x` for
`ψ * c = 1`, with the diagonal action. Untwisting by `π` identifies them with `C(G ⧸ Z, V)` when
the quotient map is proper: `F` goes to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`, and the
diagonal action becomes left translation
(`ContRepresentation.weightSpaceCoind₁EquivQuotient_centralWeightSubrepresentation`). For
`V = T*` the dual of a finite-dimensional representation `T` with central character `δ`, this is
`C_δ(G, L) ⊗ T* ≅ C(G ⧸ Z, L) ⊗ T*`. -/
noncomputable def weightSpaceCoind₁EquivQuotient (π : ContRepresentation R G V)
    (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2) (hZ : Z ≤ Subgroup.center G)
    (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) :
    (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace 1 ≃L[R] C(G ⧸ Z, V) :=
  ((π.coind₁EquivTrivial hπ).centralWeight hZ 1).toContinuousLinearEquiv.trans
    (continuousMapQuotientEquiv R hq).symm

/-- The projection formula sends `F` to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`. -/
@[simp]
theorem weightSpaceCoind₁EquivQuotient_apply_mk
    (F : (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace 1) (x : G) :
    π.weightSpaceCoind₁EquivQuotient hπ hZ hq F (x : G ⧸ Z) = π x⁻¹ ((F : C(G, V)) x) := by
  simp [weightSpaceCoind₁EquivQuotient, ContinuousLinearEquiv.trans_apply,
    Equiv.toContinuousLinearEquiv_apply]

/-- The projection formula intertwines the diagonal action on the `Z`-invariant functions of
`π.coind₁` with left translation on `C(G ⧸ Z, V)`. -/
theorem weightSpaceCoind₁EquivQuotient_centralWeightSubrepresentation (g : G)
    (F : (π.coind₁.restrict Z.subtype).toRepresentation.weightSpace 1) :
    π.weightSpaceCoind₁EquivQuotient hπ hZ hq (π.coind₁.centralWeightSubrepresentation hZ 1 g F) =
      (π.weightSpaceCoind₁EquivQuotient hπ hZ hq F).comp
        ⟨(g⁻¹ • ·), continuous_const_smul _⟩ := by
  ext y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, MulAction.Quotient.smul_mk,
    weightSpaceCoind₁EquivQuotient_apply_mk, coe_centralWeightSubrepresentation_apply,
    coind₁_apply_apply, apply_apply, smul_eq_mul, mul_inv_rev, inv_inv]

end Coinduction

end ContRepresentation
