/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Tangent spaces and curve spans of subfunctors of the loop Grassmannian

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, let `Z` be
a subfunctor of its loop Grassmannian `Gr_G`, and let `z` be a point of `Z` over `k`. A tangent
vector `x` of `G` with values in `k⸨t⸩` deforms `z` to the point `(1 + ε x) z` of `Gr_G` over the
dual numbers (`TauCeti.HopfAlgebra.loopGrassmannianDeformation`). This file studies the vectors `x`
for which the deformation lies in `Z`, and those which are derivatives of formal curves in `Z`,
points of `Z` over `k⟦X⟧`.

If `Z` is closed, then the vectors `x` with `(1 + ε x) z ∈ Z` form a `k`-submodule of
`Lie(G)(k⸨t⸩)`, the tangent space of `Z` at `z`. The motivating examples are closures of orbits of
the positive loop group. No scheme or ind-scheme structure on `Z` is used. For the sum of `x` and
`y`, consider the point `(1 + ε₁ x + ε₂ y) z` over `k ⊕ k²`, the algebra `k[ε₁, ε₂] / (ε₁, ε₂)²`. It
lies in `Z` along `ε₂ ↦ 0` and along `ε₁ ↦ 0`, and no nonzero element of the algebra goes to zero
along both maps. Since `Z` is closed the point lies in `Z`, so it does along `ε₁, ε₂ ↦ ε`. The same
argument for a square-zero extension `k ⊕ N` is
`TauCeti.HopfAlgebra.loopGrassmannianDeformation_sum_smul_mem`.

The derivatives of formal curves need not form a submodule. Their span, the curve span of `Z` at
`z`, lies in the tangent space. Both contain the vectors `x` that do not move `z`, which are
`Ad(g) Lie(G)(k⟦t⟧)` if `z` is the class of a loop `g`. So both are determined by their
intersections with `Ad(g) Lie(G)(t⁻¹k[t⁻¹])`, the tangent space of `Gr_G` at `z`.

## Main definitions

* `TauCeti.HopfAlgebra.loopGrassmannianTangentSpace hZ hz`: the tangent space at `z` of a closed
  subfunctor `Z`.
* `TauCeti.HopfAlgebra.loopGrassmannianTangentSpaceEquiv hZ hg`: at the class of a loop `g`, the
  points of `Z` over `k[ε]` that reduce to this class are the elements of the tangent space in
  `Ad(g) Lie(G)(t⁻¹k[t⁻¹])`.
* `TauCeti.HopfAlgebra.loopGrassmannianCurveTangents Z z`: the derivatives of the formal curves in
  `Z` through `z`.
* `TauCeti.HopfAlgebra.loopGrassmannianCurveSpan Z z`: their span.

## Main results

* `TauCeti.HopfAlgebra.loopGrassmannianDeformation_sum_smul_mem`: linear forms may be applied to the
  parameters of a deformation inside a closed subfunctor.
* `TauCeti.HopfAlgebra.loopGrassmannianCurveSpan_le_loopGrassmannianTangentSpace`: the curve span
  lies in the tangent space.
* `TauCeti.HopfAlgebra.adDerivation_mem_loopGrassmannianTangentSpace`,
  `TauCeti.HopfAlgebra.adDerivation_mem_loopGrassmannianCurveSpan`: translation by a loop that
  preserves `Z` acts by the adjoint action.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.1.4 for the curve span and §4.1.7 for the
  tangent space of `Gr_G`.
-/

public section

open CategoryTheory Opposite WithConv TrivSqZeroExt TauCeti.FunctorOfPoints
open scoped LaurentSeries DualNumber PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {Z Z' : Subfunctor (loopGrassmannian k H).obj}

/-! ### The tangent space of a closed subfunctor -/

section Tangent

variable {z : LoopGrassmannianPoints k H k}

/-- For parameters `r i` in `k` itself, the change of coefficients along `k → k` in the deformations
of `TauCeti.HopfAlgebra.loopGrassmannianDeformation_sum_smul_mem` does nothing. -/
private theorem loopGrassmannianDeformation_sum_C_smul_mapValue_ofId {ι : Type*} (s : Finset ι)
    (r : ι → k) (x : ι → Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)) :
    loopGrassmannianDeformation (loopGrassmannianMapValue (Algebra.ofId k k) z)
        (∑ i ∈ s, HahnSeries.C (Γ := ℤ) (r i) •
          Derivation.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k k)) (x i)) =
      loopGrassmannianDeformation z (∑ i ∈ s, r i • x i) := by
  simp only [Algebra.ofId_self, HahnSeries.mapAlgHom_id, loopGrassmannianMapValue_id,
    Derivation.mapValue_id, LinearMap.id_apply, ← LaurentSeries.algebraMap_eq_C, algebraMap_smul]

/-- **Linear forms may be applied to the parameters of a deformation inside a closed subfunctor.**
Let `Z` be a closed subfunctor of `Gr_G` and `z` a point of `Z` over `k`. Let `n i` be finitely many
elements of a `k`-module `N`, and `x i` tangent vectors. Let `φ j : k ⊕ N → R j [ε]` be a family of
homomorphisms with `φ j (n i) = r j i ε`, such that only `0 ∈ N` goes to zero under all of them. If
all the deformations `(1 + ε ∑ i, r j i (x i)) z` lie in `Z`, then so does
`(1 + ε ∑ i, l (n i) (x i)) z` for every linear form `l` on `N`. -/
theorem loopGrassmannianDeformation_sum_smul_mem (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) {N : Type u} [AddCommGroup N] [Module k N]
    [Module kᵐᵒᵖ N] [IsCentralScalar k N] {ι κ : Type*} (s : Finset ι) (n : ι → N)
    (x : ι → Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩))
    {R : κ → Type u} [∀ j, CommRing (R j)] [∀ j, Algebra k (R j)]
    (φ : ∀ j, TrivSqZeroExt k N →ₐ[k] (R j)[ε]) (hφ : ∀ m, (∀ j, φ j (inr m) = 0) → m = 0)
    {r : ∀ j, ι → R j} (hr : ∀ j, ∀ i ∈ s, φ j (inr (n i)) = inr (r j i))
    (h : ∀ j, loopGrassmannianDeformation (loopGrassmannianMapValue (Algebra.ofId k (R j)) z)
      (∑ i ∈ s, HahnSeries.C (Γ := ℤ) (r j i) •
        Derivation.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k (R j))) (x i)) ∈
          Z.obj (op (op (.of k (R j)[ε])))) (l : N →ₗ[k] k) :
    loopGrassmannianDeformation z (∑ i ∈ s, l (n i) • x i) ∈ Z.obj (op (op (.of k k[ε]))) := by
  obtain ⟨q, hq⟩ := exists_forall_mapValue_mapAlgHom_eq_derivationMulEquivLoopTangentKer s n x
  -- The deformations in question are the images of one point `q z` over `k ⊕ N`.
  have key {S : Type u} [CommRing S] [Algebra k S] (χ : TrivSqZeroExt k N →ₐ[k] S[ε]) {c : ι → S}
      (hc : ∀ i ∈ s, χ (inr (n i)) = inr (c i)) :
      loopGrassmannianMapValue χ (q • loopGrassmannianMapValue (Algebra.ofId k _) z) =
        loopGrassmannianDeformation (loopGrassmannianMapValue (Algebra.ofId k S) z)
          (∑ i ∈ s, HahnSeries.C (Γ := ℤ) (c i) •
            Derivation.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k S)) (x i)) := by
    rw [loopGrassmannianMapValue_smul, hq χ c hc, loopGrassmannianDeformation_def,
      loopGrassmannianMapValue_loopGrassmannianMapValue,
      loopGrassmannianMapValue_loopGrassmannianMapValue]
    congr 2
    exact Subsingleton.elim _ _
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff Z).1 hZ (.of k (TrivSqZeroExt k N))
    (q • loopGrassmannianMapValue (Algebra.ofId k _) z)
  have hmem {S : Type u} [CommRing S] [Algebra k S] (χ : TrivSqZeroExt k N →ₐ[k] S) :
      loopGrassmannianMapValue χ (q • loopGrassmannianMapValue (Algebra.ofId k _) z) ∈
        Z.obj (op (op (.of k S))) ↔ ∀ a ∈ I, χ a = 0 := by
    rw [loopGrassmannianMapValue_def]
    exact hI (.of k S) (CommAlgCat.ofHom χ)
  -- The ideal `I` of `k ⊕ N` that cuts out `Z` lies in `N`, since `z` is a point of `Z`, and the
  -- homomorphisms `φ j` kill it.
  have hfst (a) (ha : a ∈ I) : a.fst = 0 := by
    have h0 := (hmem ((inlAlgHom k k k).comp (fstHom k k N))).1 (by
      rw [key _ (c := 0) (by simp), Algebra.ofId_self, loopGrassmannianMapValue_id]
      simpa using loopGrassmannianMapValue_mem (inlAlgHom k k k) hz) a ha
    simpa using congrArg TrivSqZeroExt.fst h0
  have hI0 (a) (ha : a ∈ I) : a = 0 := by
    have ha' : a = inr a.snd := TrivSqZeroExt.ext (by simp [hfst a ha]) (by simp)
    rw [ha', hφ a.snd fun j ↦ ha' ▸ (hmem (φ j)).1 (key (φ j) (hr j) ▸ h j) a ha, inr_zero]
  have hl := (hmem (TrivSqZeroExt.map l)).2 fun a ha ↦ by rw [hI0 a ha, map_zero]
  rwa [key _ (c := fun i ↦ l (n i)) (by simp),
    loopGrassmannianDeformation_sum_C_smul_mapValue_ofId] at hl

/-- Linear combinations of two tangent vectors to a closed subfunctor are tangent vectors. -/
private theorem loopGrassmannianDeformation_smul_add_smul_mem (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k))))
    {x y : Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)}
    (hx : loopGrassmannianDeformation z x ∈ Z.obj (op (op (.of k k[ε]))))
    (hy : loopGrassmannianDeformation z y ∈ Z.obj (op (op (.of k k[ε])))) (a b : k) :
    loopGrassmannianDeformation z (a • x + b • y) ∈ Z.obj (op (op (.of k k[ε]))) := by
  have h := loopGrassmannianDeformation_sum_smul_mem hZ hz Finset.univ
    (fun i : Fin 2 ↦ (Pi.single i 1 : Fin 2 → k)) ![x, y]
    (fun j ↦ TrivSqZeroExt.map (LinearMap.proj (R := k) j))
    (fun m hm ↦ funext fun j ↦ by simpa using congrArg TrivSqZeroExt.snd (hm j))
    (r := fun j i ↦ (Pi.single i 1 : Fin 2 → k) j) (fun j i _ ↦ by simp)
    (fun j ↦ by
      rw [loopGrassmannianDeformation_sum_C_smul_mapValue_ofId]
      fin_cases j <;> simpa) (a • LinearMap.proj 0 + b • LinearMap.proj 1)
  simpa using h

/-- **The tangent space of a closed subfunctor `Z` of `Gr_G`** at a point `z` over `k`: the tangent
vectors `x` of `G` with values in `k⸨t⸩` for which the deformation `(1 + ε x) z` lies in `Z`. It is
a submodule since `Z` is closed. It contains the vectors `x` that do not move `z`, so different
elements may give the same point of `Z` over `k[ε]`. At the class of a loop these points correspond
to a complement of those vectors, see `TauCeti.HopfAlgebra.loopGrassmannianTangentSpaceEquiv`. -/
def loopGrassmannianTangentSpace (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) :
    Submodule k (Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)) where
  carrier := {x | loopGrassmannianDeformation z x ∈ Z.obj (op (op (.of k k[ε])))}
  add_mem' hx hy := by
    simpa using loopGrassmannianDeformation_smul_add_smul_mem hZ hz hx hy 1 1
  zero_mem' := by
    rw [Set.mem_ofPred_eq, loopGrassmannianDeformation_zero]
    exact loopGrassmannianMapValue_mem _ hz
  smul_mem' c x hx := by
    simpa using loopGrassmannianDeformation_smul_add_smul_mem hZ hz hx hx c 0

variable {hZ : IsClosedSubfunctor Z} {hz : z ∈ Z.obj (op (op (.of k k)))}
  {x : Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)}

/-- A tangent vector `x` is tangent to `Z` at `z` exactly when `(1 + ε x) z` is a point of `Z`. -/
@[simp]
theorem mem_loopGrassmannianTangentSpace_iff :
    x ∈ loopGrassmannianTangentSpace hZ hz ↔
      loopGrassmannianDeformation z x ∈ Z.obj (op (op (.of k k[ε]))) :=
  Iff.rfl

/-- The tangent space increases with the subfunctor. -/
theorem loopGrassmannianTangentSpace_mono (hZ' : IsClosedSubfunctor Z') (h : Z ≤ Z') :
    loopGrassmannianTangentSpace hZ hz ≤ loopGrassmannianTangentSpace hZ' (h _ hz) :=
  fun _ hx ↦ h _ hx

/-- Every tangent vector is tangent to `Gr_G` itself. -/
@[simp]
theorem loopGrassmannianTangentSpace_top (z : LoopGrassmannianPoints k H k) :
    loopGrassmannianTangentSpace (isClosedSubfunctor_top (F := (loopGrassmannian k H).obj))
      (z := z) trivial = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ trivial

/-- The tangent space of an intersection is the intersection of the tangent spaces. -/
theorem loopGrassmannianTangentSpace_inf (hZ' : IsClosedSubfunctor Z')
    (hz' : z ∈ Z'.obj (op (op (.of k k)))) :
    loopGrassmannianTangentSpace (hZ.inf hZ') ⟨hz, hz'⟩ =
      loopGrassmannianTangentSpace hZ hz ⊓ loopGrassmannianTangentSpace hZ' hz' := by
  ext x
  simp only [Submodule.mem_inf, mem_loopGrassmannianTangentSpace_iff]
  -- What is left is membership in the values of `Z ⊓ Z'`, which are intersections of sets.
  exact Iff.rfl

/-- **Translation acts on tangent spaces by the adjoint action.** If translation by the loop `g`
preserves the points of `Z` over `k[ε]`, then `Ad(g)` carries the tangent space of `Z` at `z` into
the tangent space at `g z`. -/
theorem adDerivation_mem_loopGrassmannianTangentSpace {g : WithConv (H →ₐ[k] k⸨X⸩)}
    (hg : ∀ y ∈ Z.obj (op (op (.of k k[ε]))),
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k k k)) g •
        (y : LoopGrassmannianPoints k H k[ε]) ∈ Z.obj (op (op (.of k k[ε]))))
    (hgz : g • z ∈ Z.obj (op (op (.of k k)))) (hx : x ∈ loopGrassmannianTangentSpace hZ hz) :
    Derivation.adDerivation k⸨X⸩ ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm g) x ∈
      loopGrassmannianTangentSpace hZ hgz := by
  rw [mem_loopGrassmannianTangentSpace_iff, ← smul_loopGrassmannianDeformation]
  exact hg _ hx

section Class

variable {g : WithConv (H →ₐ[k] k⸨X⸩)}
  {hg : loopGrassmannianClass g ∈ Z.obj (op (op (.of k k)))}

/-- The tangent space of `Z` at the class of `g` contains `Ad(g) Lie(G)(k⟦t⟧)`, the tangent vectors
whose deformations of this class are constant. -/
theorem adTangentValuedIn_lattice_le_loopGrassmannianTangentSpace :
    Bialgebra.adTangentValuedIn g (LaurentSeries.lattice k k 0) ≤
      loopGrassmannianTangentSpace hZ hg := fun x hx ↦ by
  rw [mem_loopGrassmannianTangentSpace_iff,
    loopGrassmannianDeformation_loopGrassmannianClass_eq_iff.2 (by rwa [sub_zero])]
  exact zero_mem (loopGrassmannianTangentSpace hZ hg)

/-- The tangent space of `Z` at the class of `g` is the sum of `Ad(g) Lie(G)(k⟦t⟧)` and of its
intersection with the tangent space `Ad(g) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G`. -/
theorem adTangentValuedIn_lattice_sup_inf_loopGrassmannianTangentSpace :
    Bialgebra.adTangentValuedIn g (LaurentSeries.lattice k k 0) ⊔
      Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k k 0) ⊓
        loopGrassmannianTangentSpace hZ hg = loopGrassmannianTangentSpace hZ hg := by
  rw [← sup_inf_assoc_of_le _ adTangentValuedIn_lattice_le_loopGrassmannianTangentSpace,
    (Bialgebra.isCompl_adTangentValuedIn g
      (LaurentSeries.isCompl_lattice_principalPartSubmodule 0)).sup_eq_top, top_inf_eq]

variable (hZ hg) in
/-- **The points of `Z` over `k[ε]` that reduce to the class of `g`** are the elements of the
tangent space of `Z` that lie in the tangent space `Ad(g) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G`, by
`x ↦ (1 + ε x) g`. -/
def loopGrassmannianTangentSpaceEquiv :
    ↥(loopGrassmannianTangentSpace hZ hg ⊓
      Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k k 0)) ≃
      {y : LoopGrassmannianPoints k H k[ε] // y ∈ Z.obj (op (op (.of k k[ε]))) ∧
        loopGrassmannianMapValue (fstHom k k k) y = loopGrassmannianClass g} :=
  Equiv.ofBijective (fun x ↦ ⟨loopGrassmannianDeformation (loopGrassmannianClass g) x,
    x.property.1, loopGrassmannianMapValue_fstHom_loopGrassmannianDeformation _ _⟩) <| by
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
      · have h := (loopGrassmannianTangentEquiv g).injective (a₁ := ⟨x, x.property.2⟩)
          (a₂ := ⟨y, y.property.2⟩) (Subtype.ext (by simpa using congrArg Subtype.val hxy))
        exact Subtype.ext (Subtype.mk.inj h)
      · obtain ⟨x, hx⟩ := (loopGrassmannianTangentEquiv g).surjective ⟨y, y.property.2⟩
        have h := (coe_loopGrassmannianTangentEquiv_apply x).symm.trans (congrArg Subtype.val hx)
        exact ⟨⟨x, mem_loopGrassmannianTangentSpace_iff.2 (h ▸ y.property.1), x.property⟩,
          Subtype.ext h⟩

/-- The tangent vector `x` corresponds to the class of `(1 + ε x) g`. -/
@[simp]
theorem coe_loopGrassmannianTangentSpaceEquiv_apply
    (x : ↥(loopGrassmannianTangentSpace hZ hg ⊓
      Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k k 0))) :
    (loopGrassmannianTangentSpaceEquiv hZ hg x : LoopGrassmannianPoints k H k[ε]) =
      loopGrassmannianDeformation (loopGrassmannianClass g) x :=
  (rfl)

end Class

end Tangent

/-! ### The curve span -/

section Curve

variable {z : LoopGrassmannianPoints k H k}

variable (Z z) in
/-- **Derivatives of formal curves**: the tangent vectors `x` for which `(1 + ε x) z` is the value
at `X = ε` of a formal curve in `Z`, a point of `Z` over `k⟦X⟧`. Its value at `X = 0` is then `z`,
by `TauCeti.HopfAlgebra.loopGrassmannianMapValue_fstHom_comp_aevalOfPowEqZero_eq`. -/
def loopGrassmannianCurveTangents : Set (Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)) :=
  {x | ∃ γ : LoopGrassmannianPoints k H k⟦X⟧, γ ∈ Z.obj (op (op (.of k k⟦X⟧))) ∧
    loopGrassmannianMapValue (PowerSeries.aevalOfPowEqZero ε DualNumber.eps_pow_two) γ =
      loopGrassmannianDeformation z x}

variable {x : Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)}

/-- Membership in the set of derivatives of formal curves. -/
@[simp]
theorem mem_loopGrassmannianCurveTangents_iff : x ∈ loopGrassmannianCurveTangents Z z ↔
    ∃ γ : LoopGrassmannianPoints k H k⟦X⟧, γ ∈ Z.obj (op (op (.of k k⟦X⟧))) ∧
      loopGrassmannianMapValue (PowerSeries.aevalOfPowEqZero ε DualNumber.eps_pow_two) γ =
        loopGrassmannianDeformation z x :=
  Iff.rfl

/-- A formal curve whose value at `X = ε` is a deformation of `z` has the value `z` at `X = 0`,
the reduction of its value at `X = ε` modulo `ε`. -/
theorem loopGrassmannianMapValue_fstHom_comp_aevalOfPowEqZero_eq
    {γ : LoopGrassmannianPoints k H k⟦X⟧}
    (hγ : loopGrassmannianMapValue (PowerSeries.aevalOfPowEqZero ε DualNumber.eps_pow_two) γ =
      loopGrassmannianDeformation z x) :
    loopGrassmannianMapValue
      ((fstHom k k k).comp (PowerSeries.aevalOfPowEqZero ε DualNumber.eps_pow_two)) γ = z := by
  rw [← loopGrassmannianMapValue_loopGrassmannianMapValue, hγ,
    loopGrassmannianMapValue_fstHom_loopGrassmannianDeformation]

/-- A subfunctor with a formal curve through `z` contains `z`. -/
theorem mem_of_mem_loopGrassmannianCurveTangents (hx : x ∈ loopGrassmannianCurveTangents Z z) :
    z ∈ Z.obj (op (op (.of k k))) := by
  obtain ⟨γ, hγ, h⟩ := hx
  rw [← loopGrassmannianMapValue_fstHom_comp_aevalOfPowEqZero_eq h]
  exact loopGrassmannianMapValue_mem _ hγ

/-- The set of derivatives of formal curves increases with the subfunctor. -/
theorem loopGrassmannianCurveTangents_mono (h : Z ≤ Z') (z : LoopGrassmannianPoints k H k) :
    loopGrassmannianCurveTangents Z z ⊆ loopGrassmannianCurveTangents Z' z :=
  fun _ ⟨γ, hγ, h'⟩ ↦ ⟨γ, h _ hγ, h'⟩

/-- If translation by the loop `g` preserves the points of `Z` over `k⟦X⟧`, then `Ad(g)` carries
derivatives of formal curves in `Z` through `z` to derivatives of formal curves in `Z` through
`g z`. -/
theorem adDerivation_mem_loopGrassmannianCurveTangents {g : WithConv (H →ₐ[k] k⸨X⸩)}
    (hg : ∀ y ∈ Z.obj (op (op (.of k k⟦X⟧))),
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (Algebra.ofId k k⟦X⟧)) g •
        (y : LoopGrassmannianPoints k H k⟦X⟧) ∈ Z.obj (op (op (.of k k⟦X⟧))))
    (hx : x ∈ loopGrassmannianCurveTangents Z z) :
    Derivation.adDerivation k⸨X⸩ ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm g) x ∈
      loopGrassmannianCurveTangents Z (g • z) := by
  obtain ⟨γ, hγ, h⟩ := hx
  refine ⟨_, hg γ hγ, ?_⟩
  rw [loopGrassmannianMapValue_smul, h, ← smul_loopGrassmannianDeformation,
    AlgHom.mapValue_mapValue, ← HahnSeries.mapAlgHom_comp,
    Subsingleton.elim (AlgHom.comp _ (Algebra.ofId k k⟦X⟧)) (inlAlgHom k k k)]

variable (Z z) in
/-- **The curve span of `Z` at `z`**: the `k`-submodule spanned by the derivatives of the formal
curves in `Z` through `z`. The derivatives themselves need not form a submodule. -/
def loopGrassmannianCurveSpan :
    Submodule k (Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)) :=
  Submodule.span k (loopGrassmannianCurveTangents Z z)

/-- The curve span is the span of the derivatives of formal curves. -/
theorem loopGrassmannianCurveSpan_def : loopGrassmannianCurveSpan Z z =
    Submodule.span k (loopGrassmannianCurveTangents Z z) :=
  (rfl)

/-- The curve span contains the derivatives of formal curves. -/
theorem subset_loopGrassmannianCurveSpan :
    loopGrassmannianCurveTangents Z z ⊆ loopGrassmannianCurveSpan Z z :=
  Submodule.subset_span

/-- The curve span increases with the subfunctor. -/
theorem loopGrassmannianCurveSpan_mono (h : Z ≤ Z') (z : LoopGrassmannianPoints k H k) :
    loopGrassmannianCurveSpan Z z ≤ loopGrassmannianCurveSpan Z' z :=
  Submodule.span_mono (loopGrassmannianCurveTangents_mono h z)

/-- **The curve span of a closed subfunctor lies in its tangent space.** -/
theorem loopGrassmannianCurveSpan_le_loopGrassmannianTangentSpace (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) :
    loopGrassmannianCurveSpan Z z ≤ loopGrassmannianTangentSpace hZ hz :=
  Submodule.span_le.2 fun _ ⟨_, hγ, h⟩ ↦
    mem_loopGrassmannianTangentSpace_iff.2 (h ▸ loopGrassmannianMapValue_mem _ hγ)

/-- **Translation acts on curve spans by the adjoint action.** If translation by the loop `g`
preserves the points of `Z` over `k⟦X⟧`, then `Ad(g)` carries the curve span of `Z` at `z` into the
curve span at `g z`. -/
theorem adDerivation_mem_loopGrassmannianCurveSpan {g : WithConv (H →ₐ[k] k⸨X⸩)}
    (hg : ∀ y ∈ Z.obj (op (op (.of k k⟦X⟧))),
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (Algebra.ofId k k⟦X⟧)) g •
        (y : LoopGrassmannianPoints k H k⟦X⟧) ∈ Z.obj (op (op (.of k k⟦X⟧))))
    (hx : x ∈ loopGrassmannianCurveSpan Z z) :
    Derivation.adDerivation k⸨X⸩ ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm g) x ∈
      loopGrassmannianCurveSpan Z (g • z) := by
  have h : loopGrassmannianCurveSpan Z z ≤ (loopGrassmannianCurveSpan Z (g • z)).comap
      ((Derivation.adRepresentation k⸨X⸩
        ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm g)).restrictScalars k) :=
    Submodule.span_le.2 fun y hy ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
        Derivation.adRepresentation_apply]
      exact subset_loopGrassmannianCurveSpan (adDerivation_mem_loopGrassmannianCurveTangents hg hy)
  simpa using h hx

/-- The curve span of `Z` at the class of `g` contains `Ad(g) Lie(G)(k⟦t⟧)`, the derivatives of the
constant curve. -/
theorem adTangentValuedIn_lattice_le_loopGrassmannianCurveSpan {g : WithConv (H →ₐ[k] k⸨X⸩)}
    (hg : loopGrassmannianClass g ∈ Z.obj (op (op (.of k k)))) :
    Bialgebra.adTangentValuedIn g (LaurentSeries.lattice k k 0) ≤
      loopGrassmannianCurveSpan Z (loopGrassmannianClass g) := fun x hx ↦ by
  refine subset_loopGrassmannianCurveSpan
    ⟨_, loopGrassmannianMapValue_mem (Algebra.ofId k k⟦X⟧) hg, ?_⟩
  rw [loopGrassmannianDeformation_loopGrassmannianClass_eq_iff.2 (by rwa [sub_zero]),
    loopGrassmannianDeformation_zero, loopGrassmannianMapValue_loopGrassmannianMapValue,
    Subsingleton.elim (AlgHom.comp _ (Algebra.ofId k k⟦X⟧)) (inlAlgHom k k k)]

/-- The curve span of `Z` at the class of `g` is the sum of `Ad(g) Lie(G)(k⟦t⟧)` and of its
intersection with the tangent space `Ad(g) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G`. -/
theorem adTangentValuedIn_lattice_sup_inf_loopGrassmannianCurveSpan {g : WithConv (H →ₐ[k] k⸨X⸩)}
    (hg : loopGrassmannianClass g ∈ Z.obj (op (op (.of k k)))) :
    Bialgebra.adTangentValuedIn g (LaurentSeries.lattice k k 0) ⊔
      Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k k 0) ⊓
        loopGrassmannianCurveSpan Z (loopGrassmannianClass g) =
      loopGrassmannianCurveSpan Z (loopGrassmannianClass g) := by
  rw [← sup_inf_assoc_of_le _ (adTangentValuedIn_lattice_le_loopGrassmannianCurveSpan hg),
    (Bialgebra.isCompl_adTangentValuedIn g
      (LaurentSeries.isCompl_lattice_principalPartSubmodule 0)).sup_eq_top, top_inf_eq]

end Curve

end

end TauCeti.HopfAlgebra
