/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.BaseChange
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Conjugation

/-!
# Galois cohomology of an affine group, restriction maps and the kernel `ker¹`

Let `G = Spec A` be an affine group over a field `k`, commutative or not. This file defines the
pointed set `H¹(k, G)` of continuous cocycles `Gal(kˢ/k) → G(kˢ)` modulo coboundaries, and its
restriction map to an extension field. The restriction map does not depend on the embedding of
separable closures. For a family of extension fields, for example all completions of a number field,
the common kernel of the restriction maps is the Tate–Shafarevich set `ker¹(k, G)`.

For commutative coefficients, Mathlib has the group `ContinuousCohomology.tateShafarevich`.

## Main definitions

* `TauCeti.GaloisH1`: the pointed set `H¹(k, G)`.
* `TauCeti.GaloisH1.map`: functoriality of `H¹(k, G)` in `G`.
* `TauCeti.GaloisH1.baseChange`: the restriction map `H¹(k, G) → H¹(K, G_K)`.
* `TauCeti.GaloisH1.tateShafarevich`: the classes that become trivial over each field of a family.

## Main results

* `TauCeti.GaloisH1.map_id` and `TauCeti.GaloisH1.map_comp`: the identity and composition laws.
* `TauCeti.GaloisH1.baseChange_mk`: the restriction map can be computed with any embedding of
  separable closures.
* `TauCeti.GaloisH1.baseChange_mk_eq_one_iff_exists_mul_eq`: the class of a cocycle becomes trivial
  over an extension field if and only if a twisted action on points has a fixed point.
* `TauCeti.GaloisH1.map_baseChange`: the restriction map is natural in `G`.
* `TauCeti.GaloisH1.map_mem_tateShafarevich`: `ker¹(k, G)` is functorial in `G`.
* `BialgEquiv.subsingleton_nonabelianH1_galoisPoints`: triviality of the continuous nonabelian first
  cohomology of Galois points transports along an equivalence of Hopf algebras over a commutative
  semiring.

* `MulEquiv.subsingleton_nonabelianH1_galoisPoints`: triviality follows from an
  equivariant group isomorphism to a group whose locally constant cocycles are coboundaries.
* `TauCeti.GaloisPoints.subsingleton_nonabelianH1_of_forall_exists_eq_inv_mul_mapValue`: the case of
  the convolution group of points itself.

## References

* R. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
  §7.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §4.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.1, Lemma 1.
-/

public section

open TensorProduct

namespace TauCeti

variable (k : Type*) [Field k] (A : Type*) [Semiring A] [_root_.HopfAlgebra k A]

/-- **The Galois cohomology set `H¹(k, G)`** of the affine group `G = Spec A` over the field `k`:
continuous cocycles of the absolute Galois group in the discrete group `G(kˢ)`, modulo
coboundaries. -/
abbrev GaloisH1 : Type _ :=
  NonabelianH1 (AbsoluteGaloisGroup k) (GaloisPoints k A (SeparableClosure k))

namespace GaloisH1

variable {k A} {B : Type*} [Semiring B] [_root_.HopfAlgebra k B]

/-- The map `H¹(k, Spec B) → H¹(k, Spec A)` of a homomorphism `A →ₐc[k] B` of Hopf algebras. -/
noncomputable def map (φ : A →ₐc[k] B) : GaloisH1 k B → GaloisH1 k A :=
  NonabelianH1.map (.id _) (GaloisPoints.map _ φ) fun σ x ↦ GaloisPoints.map_smul φ σ x

/-- The induced map is the compatible-pair map with identity on the Galois group. -/
theorem map_def (φ : A →ₐc[k] B) :
    map φ = NonabelianH1.map (.id _) (GaloisPoints.map _ φ) fun σ x ↦ GaloisPoints.map_smul φ σ x :=
  (rfl)

/-- The map of a homomorphism of Hopf algebras on the class of a cocycle. -/
@[simp]
theorem map_mk (φ : A →ₐc[k] B)
    (c : NonabelianH1.Cocycle (AbsoluteGaloisGroup k) (GaloisPoints k B (SeparableClosure k))) :
    map φ (.mk c) =
      .mk (c.map (.id _) (GaloisPoints.map _ φ) fun σ x ↦ GaloisPoints.map_smul φ σ x) :=
  NonabelianH1.map_mk _ _ _ c

/-- The map of a homomorphism of Hopf algebras preserves the base point. -/
@[simp]
theorem map_one (φ : A →ₐc[k] B) : map φ 1 = 1 :=
  NonabelianH1.map_one _ _ _

/-- The identity homomorphism induces the identity on Galois cohomology. -/
@[simp]
theorem map_id : map (BialgHom.id k A) = id := by
  simp only [map_def]
  refine Eq.trans ?_ NonabelianH1.map_id
  exact NonabelianH1.map_eq_map_of_conj _ _ 1
    (fun g ↦ by simp) (fun x ↦ by simp [GaloisPoints.map_id])

/-- The map of a composite of homomorphisms is the composite of the induced maps. -/
theorem map_comp {C : Type*} [Semiring C] [_root_.HopfAlgebra k C]
    (ψ : B →ₐc[k] C) (φ : A →ₐc[k] B) (c : GaloisH1 k C) :
    map (ψ.comp φ) c = map φ (map ψ c) := by
  simp only [map_def]
  rw [NonabelianH1.map_map (.id (AbsoluteGaloisGroup k)) (GaloisPoints.map _ ψ)
    (fun σ x ↦ GaloisPoints.map_smul ψ σ x) (.id (AbsoluteGaloisGroup k))
    (GaloisPoints.map _ φ) (fun σ x ↦ GaloisPoints.map_smul φ σ x)]
  exact congrFun (NonabelianH1.map_eq_map_of_conj _ _ 1
    (fun g ↦ by simp) (fun x ↦ by simp [GaloisPoints.map_comp])) c

variable (K : Type*) [Field K] [Algebra k K]

variable (k A) in
/-- **The restriction map `H¹(k, G) → H¹(K, G_K)`** for an extension field `K` of `k`. The
definition chooses an embedding `kˢ → Kˢ`; by `baseChange_eq_map` each embedding gives the same
map. -/
noncomputable def baseChange : GaloisH1 k A → GaloisH1 K (K ⊗[k] A) :=
  let τ : SeparableClosure k →ₐ[k] SeparableClosure K := IsSepClosed.lift
  NonabelianH1.map (absoluteGaloisGroupMap τ) (GaloisPoints.baseChange K A τ) fun g x ↦
    GaloisPoints.baseChange_smul K (fun y ↦ (absoluteGaloisGroupMap_commutes τ g y).symm) x

/-- **The restriction map does not depend on the embedding of separable closures.** -/
theorem baseChange_eq_map (τ : SeparableClosure k →ₐ[k] SeparableClosure K) :
    baseChange k A K = NonabelianH1.map (absoluteGaloisGroupMap τ) (GaloisPoints.baseChange K A τ)
      fun g x ↦ GaloisPoints.baseChange_smul K
        (fun y ↦ (absoluteGaloisGroupMap_commutes τ g y).symm) x := by
  obtain ⟨s, hs⟩ := τ.exists_comp_eq_of_normal IsSepClosed.lift
  refine NonabelianH1.map_eq_map_of_conj
    (fun g x ↦ GaloisPoints.baseChange_smul K
      (fun y ↦ (absoluteGaloisGroupMap_commutes τ g y).symm) x) _ s (fun g ↦ ?_) fun x ↦ ?_
  · rw [← hs, absoluteGaloisGroupMap_comp]
  · rw [← hs, GaloisPoints.baseChange_comp_algEquiv]

/-- The restriction map on the class of a cocycle, for any embedding of separable closures. -/
theorem baseChange_mk (τ : SeparableClosure k →ₐ[k] SeparableClosure K)
    (c : NonabelianH1.Cocycle (AbsoluteGaloisGroup k) (GaloisPoints k A (SeparableClosure k))) :
    baseChange k A K (.mk c) = .mk (c.map (absoluteGaloisGroupMap τ) (GaloisPoints.baseChange K A τ)
      fun g x ↦ GaloisPoints.baseChange_smul K
        (fun y ↦ (absoluteGaloisGroupMap_commutes τ g y).symm) x) := by
  rw [baseChange_eq_map K τ, NonabelianH1.map_mk]

/-- **A Galois cohomology class becomes trivial over `K` exactly when a twisted action on points has
a fixed point.** Let `τ` be an embedding of separable closures. The class of a cocycle `c` becomes
trivial over `K` if and only if there is a point `y` of `G` over the separable closure of `K` with
`τ(c_σ) g(y) = y` for every `g` in the Galois group of `K`, where `σ` is the restriction of `g`
along `τ`. -/
theorem baseChange_mk_eq_one_iff_exists_mul_eq (τ : SeparableClosure k →ₐ[k] SeparableClosure K)
    (c : NonabelianH1.Cocycle (AbsoluteGaloisGroup k) (GaloisPoints k A (SeparableClosure k))) :
    baseChange k A K (.mk c) = 1 ↔ ∃ y : WithConv (A →ₐ[k] SeparableClosure K),
      ∀ g : AbsoluteGaloisGroup K,
        AlgHom.mapValue τ ((GaloisPoints.equiv k A _).symm (c (absoluteGaloisGroupMap τ g))) *
          AlgHom.mapValue (g.toAlgHom.restrictScalars k) y = y := by
  let E : WithConv (A →ₐ[k] SeparableClosure K) ≃*
      GaloisPoints K (K ⊗[k] A) (SeparableClosure K) :=
    AlgHom.baseChangePointsMulEquiv.trans (GaloisPoints.equiv K (K ⊗[k] A) _)
  have hE (g : AbsoluteGaloisGroup K) (y : WithConv (A →ₐ[k] SeparableClosure K)) :
      E (AlgHom.mapValue (g.toAlgHom.restrictScalars k) y) = g • E y :=
    GaloisPoints.ext_one_tmul K fun b ↦ by simp [E]
  rw [baseChange_mk K τ, NonabelianH1.mk_eq_one_iff,
    (E.toEquiv.trans (Equiv.inv _)).surjective.exists]
  refine exists_congr fun y ↦ forall_congr' fun g ↦ ?_
  rw [← E.injective.eq_iff, _root_.map_mul, hE, NonabelianH1.Cocycle.map_apply,
    GaloisPoints.baseChange_apply]
  simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Equiv.inv_apply,
    inv_inv, smul_inv', eq_mul_inv_iff_mul_eq]
  -- `E` is the composite in `GaloisPoints.baseChange_apply`
  exact Iff.rfl

/-- The restriction map preserves the base point. -/
@[simp]
theorem baseChange_one : baseChange k A K 1 = 1 :=
  NonabelianH1.map_one _ _ _

/-- The restriction map is natural in the group. -/
theorem map_baseChange (φ : A →ₐc[k] B) (c : GaloisH1 k B) :
    map (Bialgebra.TensorProduct.map (BialgHom.id K K) φ) (baseChange k B K c) =
      baseChange k A K (map φ c) := by
  let τ : SeparableClosure k →ₐ[k] SeparableClosure K := IsSepClosed.lift
  simp only [map_def]
  rw [baseChange_eq_map K τ, baseChange_eq_map K τ]
  rw [NonabelianH1.map_map (absoluteGaloisGroupMap τ) (GaloisPoints.baseChange K B τ)
    (fun g x ↦ GaloisPoints.baseChange_smul K
      (fun y ↦ (absoluteGaloisGroupMap_commutes τ g y).symm) x) (.id (AbsoluteGaloisGroup K))
    (GaloisPoints.map _ (Bialgebra.TensorProduct.map (BialgHom.id K K) φ))
    (fun σ x ↦ GaloisPoints.map_smul _ σ x),
    NonabelianH1.map_map (.id (AbsoluteGaloisGroup k)) (GaloisPoints.map _ φ)
      (fun σ x ↦ GaloisPoints.map_smul φ σ x) (absoluteGaloisGroupMap τ)
      (GaloisPoints.baseChange K A τ) (fun g x ↦ GaloisPoints.baseChange_smul K
        (fun y ↦ (absoluteGaloisGroupMap_commutes τ g y).symm) x)]
  exact congrFun (NonabelianH1.map_eq_map_of_conj _ _ 1
    (fun g ↦ by simp) (fun x ↦ by simpa using GaloisPoints.map_baseChange K φ τ x)) c

variable {V : Type*} (E : V → Type*) [∀ v, Field (E v)] [∀ v, Algebra k (E v)]

variable (k A) in
/-- **The Tate–Shafarevich set `ker¹(k, G)`** of a family `E v` of extension fields of `k`: the
classes in `H¹(k, G)` whose restriction to each `E v` is trivial. -/
def tateShafarevich : Set (GaloisH1 k A) :=
  {c | ∀ v, baseChange k A (E v) c = 1}

/-- A class is in `ker¹(k, G)` exactly when each restriction is trivial. -/
@[simp]
theorem mem_tateShafarevich {c : GaloisH1 k A} :
    c ∈ tateShafarevich k A E ↔ ∀ v, baseChange k A (E v) c = 1 :=
  Iff.rfl

/-- The base point is in `ker¹(k, G)`. -/
theorem one_mem_tateShafarevich : 1 ∈ tateShafarevich k A E :=
  fun v ↦ baseChange_one (A := A) (E v)

/-- **`ker¹(k, G)` is functorial in `G`.** -/
theorem map_mem_tateShafarevich (φ : A →ₐc[k] B) {c : GaloisH1 k B}
    (hc : c ∈ tateShafarevich k B E) : map φ c ∈ tateShafarevich k A E := fun v ↦ by
  rw [← map_baseChange, hc v, map_one]

/-- `ker¹(k, G)` becomes larger when one removes fields from the family. -/
theorem tateShafarevich_subset_comp {W : Type*} (f : W → V) :
    tateShafarevich k A E ⊆ tateShafarevich k A fun w ↦ E (f w) :=
  fun _ hc w ↦ hc (f w)

end GaloisH1

end TauCeti

section Transport

open TauCeti

variable {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [TopologicalSpace (L ≃ₐ[k] L)]

/-- If the Galois points of `B` have trivial first cohomology, then so do those of any
bialgebra-equivalent Hopf algebra `A`. -/
theorem BialgEquiv.subsingleton_nonabelianH1_galoisPoints {A B : Type*} [Semiring A]
    [_root_.HopfAlgebra k A] [Semiring B] [_root_.HopfAlgebra k B] (e : A ≃ₐc[k] B)
    [Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k B L))] :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k A L)) :=
  (NonabelianH1.map_leftInverse (ψ := .id _) (ψ' := .id _)
    (φ := GaloisPoints.map L e.symm.toBialgHom)
    (φ' := GaloisPoints.map L e.toBialgHom)
    (fun σ x ↦ GaloisPoints.map_smul _ σ x)
    (fun σ x ↦ GaloisPoints.map_smul _ σ x)
    (fun _ ↦ rfl) fun x ↦ by ext; simp).injective.subsingleton

/-- Suppose `e` identifies the convolution group of `L`-valued points of `A` with `B` and
intertwines the action of `L ≃ₐ[k] L` with `φ`. If every locally constant cocycle for `φ` is a
coboundary, then the first cohomology of the Galois points is trivial. -/
theorem MulEquiv.subsingleton_nonabelianH1_galoisPoints {A B : Type*} [Semiring A]
    [_root_.HopfAlgebra k A] [Group B] (e : WithConv (A →ₐ[k] L) ≃* B) (φ : (L ≃ₐ[k] L) → B →* B)
    (he : ∀ (σ : L ≃ₐ[k] L) x, e (AlgHom.mapValue (H := A) (σ : L →ₐ[k] L) x) = φ σ (e x))
    (h : ∀ c : (L ≃ₐ[k] L) → B, IsLocallyConstant c → (∀ σ τ, c (σ * τ) = c σ * φ σ (c τ)) →
      ∃ X, ∀ σ, c σ * φ σ X = X) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k A L)) := by
  let e' : GaloisPoints k A L ≃* B := (GaloisPoints.equiv k A L).symm.trans e
  have he' (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) : e' (σ • x) = φ σ (e' x) := by
    simp only [e', MulEquiv.trans_apply, GaloisPoints.equiv_symm_smul, he]
  refine subsingleton_of_forall_eq 1 fun c ↦ c.induction_on fun f ↦ ?_
  obtain ⟨X, hX⟩ := h (fun σ ↦ e' (f σ))
    ((IsLocallyConstant.iff_continuous _).2 f.continuous |>.comp e')
    fun σ τ ↦ by rw [f.apply_mul, map_mul, he']
  refine NonabelianH1.mk_eq_one_iff.2 ⟨e'.symm X⁻¹, fun σ ↦ e'.injective ?_⟩
  simpa [he'] using (eq_mul_inv_iff_mul_eq.mpr (hX σ))

/-- If every locally constant `1`-cocycle in the convolution group of `L`-valued points of `A` is a
coboundary, then the first cohomology of the Galois points is trivial. -/
theorem TauCeti.GaloisPoints.subsingleton_nonabelianH1_of_forall_exists_eq_inv_mul_mapValue
    {A : Type*} [Semiring A] [_root_.HopfAlgebra k A]
    (h : ∀ c : (L ≃ₐ[k] L) → WithConv (A →ₐ[k] L), IsLocallyConstant c →
      (∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[k] L) (c δ)) →
        ∃ b, ∀ γ, c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[k] L) b) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k A L)) :=
  (MulEquiv.refl _).subsingleton_nonabelianH1_galoisPoints
    (fun γ ↦ AlgHom.mapValue (γ : L →ₐ[k] L)) (fun _ _ ↦ rfl) fun c hc hmul ↦
      let ⟨b, hb⟩ := h c hc hmul
      ⟨b⁻¹, fun γ ↦ by rw [hb, map_inv, mul_inv_cancel_right]⟩

end Transport
