/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwoSidedTranslation
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# The conjugation action of an affine group on itself as a comodule algebra

Let `H` be a commutative Hopf algebra over a commutative semiring `R`, the coordinate ring of the
affine group `G = Spec H`. The group `G` acts on itself on the right by conjugation,
`(x, g) ↦ g⁻¹ * x * g`. This file records that action as a right comodule algebra structure on
`H` over itself (`TauCeti.HopfAlgebra.conjugationComoduleAlgebra`), and names its coinvariants:
the **conjugation-invariant functions** `O(G)^G`
(`TauCeti.HopfAlgebra.conjugationInvariants`), the coordinate ring of the conjugation quotient
`G // G`.

The left-action coordinate morphism `TauCeti.HopfAlgebra.conjugationAlgHom` puts the conjugating
variable first. The right coaction here puts the acted-on variable first, as the convention of
`TauCeti.ComoduleAlgebra` requires, and conjugates by the inverse point so that coassociativity
holds without commutativity of `G`. Both actions have the same invariants
(`TauCeti.HopfAlgebra.mem_conjugationInvariants_iff_conjugationAlgHom`).

An invariant function takes the same value at conjugate points: for every commutative
`R`-algebra `A` and all `g, x ∈ G(A)`, `f(g x g⁻¹) = f(x)`
(`TauCeti.HopfAlgebra.conjugationInvariants_apply_conj`). Restricting points of `G` to the
invariants is therefore constant on `G(A)`-conjugacy classes
(`TauCeti.HopfAlgebra.comp_val_conjugationInvariants_conj`); this is the conjugation invariance
of the quotient map `χ_G : G → G // G` on points.

## Main declarations

* `TauCeti.HopfAlgebra.conjugationCoactAlgHom`: the coordinate morphism of right conjugation.
* `TauCeti.HopfAlgebra.productMap_comp_conjugationCoactAlgHom`: on points it is
  `(x, g) ↦ g⁻¹ * x * g`.
* `TauCeti.HopfAlgebra.toConv_mulTensor_comp_conjugationCoactAlgHom`: the same for a linear
  functional `φ` in place of the point `x`, with convolution products.
* `TauCeti.HopfAlgebra.exists_finset_forall_conj_apply_eq_sum`: finitely many members of a family of
  rational points determine the values of given functions at all conjugates of all members.
* `TauCeti.HopfAlgebra.conjugationComoduleAlgebra`: the conjugation action as a comodule algebra.
* `TauCeti.HopfAlgebra.conjugationInvariants`: the conjugation-invariant functions.
* `TauCeti.HopfAlgebra.mem_conjugationInvariants_iff_forall_conj`: a function is invariant
  exactly when it is constant on conjugacy classes of points with values in every commutative
  algebra.
* `TauCeti.HopfAlgebra.conjugationInvariants_eq_classFunctions`: the invariant functions are the
  class functions.
* `TauCeti.HopfAlgebra.convMul_convMul_inv_apply_of_mem_classFunctions`: a class function takes the
  same value on a functional `φ` and on its conjugates `g * φ * g⁻¹`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §3.5 and §10.20.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS **25** (1965),
  §6.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

universe u v w

variable {R : Type u} {H : Type v} [CommSemiring R] [CommSemiring H]
variable [_root_.HopfAlgebra R H]

variable (R H) in
/-- The coordinate algebra morphism `H → H ⊗[R] H` of the right conjugation action
`(x, g) ↦ g⁻¹ * x * g` of an affine group on itself. The first tensor factor is the acted-on
variable and the second the acting variable: as a universal point it is `i₂⁻¹ * i₁ * i₂`. -/
noncomputable def conjugationCoactAlgHom : H →ₐ[R] H ⊗[R] H :=
  BialgHom.twoSidedTranslationCoactAlgHom (BialgHom.id R H) (BialgHom.id R H)

/-- Translation along two identity maps is right conjugation. -/
theorem _root_.BialgHom.twoSidedTranslationCoactAlgHom_id :
    BialgHom.twoSidedTranslationCoactAlgHom (BialgHom.id R H) (BialgHom.id R H) =
      conjugationCoactAlgHom R H :=
  (rfl)

/-- The conjugation coaction is the convolution product `i₂⁻¹ * i₁ * i₂` of the two universal
tensor-factor points. -/
theorem toConv_conjugationCoactAlgHom :
    toConv (conjugationCoactAlgHom R H) =
      (toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H))⁻¹ *
        toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) *
        toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) := by
  rw [← BialgHom.twoSidedTranslationCoactAlgHom_id,
    BialgHom.toConv_twoSidedTranslationCoactAlgHom, BialgHom.mapDomain_id,
    MonoidHom.id_apply]

/-- Evaluating the conjugation coaction at an acted-on point `x` and an acting point `g` gives
`g⁻¹ * x * g`. -/
@[simp]
theorem productMap_comp_conjugationCoactAlgHom {A : Type w} [CommSemiring A] [Algebra R A]
    (x g : WithConv (H →ₐ[R] A)) :
    (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp (conjugationCoactAlgHom R H) =
      (g⁻¹ * x * g).ofConv := by
  simpa only [BialgHom.twoSidedTranslationCoactAlgHom_id, BialgHom.mapDomain_id,
    MonoidHom.id_apply] using
    BialgHom.productMap_comp_twoSidedTranslationCoactAlgHom
      (BialgHom.id R H) (BialgHom.id R H) x g

/-- **Conjugation of linear functionals.** For a linear map `φ : H → B` with values in a commutative
algebra and a `B`-valued point `g`, evaluating the conjugation coaction at `φ` in the acted-on
variable and at `g` in the acting variable gives the convolution product `g⁻¹ * φ * g`. -/
theorem toConv_mulTensor_comp_conjugationCoactAlgHom {B : Type w} [CommSemiring B]
    [Algebra R B] (φ : WithConv (H →ₗ[R] B)) (g : WithConv (H →ₐ[R] B)) :
    toConv ((mulTensor φ (toConv g.ofConv.toLinearMap)).ofConv ∘ₗ
        (conjugationCoactAlgHom R H).toLinearMap) =
      toConv (g⁻¹).ofConv.toLinearMap * φ * toConv g.ofConv.toLinearMap := by
  let i₁ : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeLeft
  let i₂ : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeRight
  have hcoact : toConv (conjugationCoactAlgHom R H).toLinearMap =
      toConv (toConv i₂)⁻¹.ofConv.toLinearMap * toConv i₁.toLinearMap *
        toConv i₂.toLinearMap := by
    rw [← ofConv_toConv (conjugationCoactAlgHom R H), toConv_conjugationCoactAlgHom,
      AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
  rw [← ofConv_toConv (conjugationCoactAlgHom R H).toLinearMap, hcoact]
  set ψ := (mulTensor φ (toConv g.ofConv.toLinearMap)).ofConv with hψ
  -- `ψ` is semilinear over the second tensor factor, along `g`.
  have hmul (t : H ⊗[R] H) (a : H) : ψ (t * 1 ⊗ₜ a) = ψ t * g.ofConv a := by
    induction t with
    | tmul x y => simp [hψ, mul_assoc]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  have hinner : toConv (ψ ∘ₗ (toConv (toConv i₂)⁻¹.ofConv.toLinearMap *
      toConv i₁.toLinearMap).ofConv) = toConv (g⁻¹).ofConv.toLinearMap * φ :=
    LinearMap.toConv_comp_convMul_of_forall ψ fun x y ↦ by simp [hψ, i₁, i₂, mul_comm]
  refine LinearMap.toConv_comp_convMul_of_forall ψ fun x y ↦ ?_
  rw [← hinner]
  simp [i₂, hmul]

/-- **The conjugation action of an affine group on itself, as a comodule algebra structure on
`H` over itself.** Its coaction is `TauCeti.HopfAlgebra.conjugationCoactAlgHom`. It is not an
instance, since `H` already carries the regular comodule algebra structure
`TauCeti.ComoduleAlgebra.instSelf` of right translation. -/
@[implicit_reducible]
noncomputable def conjugationComoduleAlgebra : ComoduleAlgebra R H H :=
  BialgHom.twoSidedTranslationComoduleAlgebra (BialgHom.id R H) (BialgHom.id R H)

/-- The coaction of the conjugation comodule algebra is the conjugation coaction. -/
-- Not `@[simp]`: the instance unfolds to a corestricted biregular comodule, so `simp` already
-- rewrites the left-hand side by `Comodule.corestrict_coact`.
theorem conjugationComoduleAlgebra_coact_apply (a : H) :
    letI := conjugationComoduleAlgebra (R := R) (H := H)
    Comodule.coact (R := R) (C := H) a = conjugationCoactAlgHom R H a := by
  simpa only [conjugationComoduleAlgebra, BialgHom.twoSidedTranslationCoactAlgHom_id] using
    BialgHom.twoSidedTranslationComoduleAlgebra_coact_apply
      (BialgHom.id R H) (BialgHom.id R H) a

/-- The coaction algebra morphism of the conjugation comodule algebra is the conjugation
coaction. -/
-- Priority `high`: it goes before `BialgHom.twoSidedTranslationComoduleAlgebra_coactAlgHom`, which
-- also matches because `conjugationComoduleAlgebra` unfolds to the two-sided translation instance.
@[simp high]
theorem conjugationComoduleAlgebra_coactAlgHom :
    letI := conjugationComoduleAlgebra (R := R) (H := H)
    ComoduleAlgebra.coactAlgHom R H H = conjugationCoactAlgHom R H := by
  simpa only [conjugationComoduleAlgebra, BialgHom.twoSidedTranslationCoactAlgHom_id] using
    BialgHom.twoSidedTranslationComoduleAlgebra_coactAlgHom
      (BialgHom.id R H) (BialgHom.id R H)

/-- **Finitely many points determine the conjugates.** Let `x` be a family of rational points of an
affine group over a Noetherian ring `R`, and let `s` be a finite set of functions on the group. Then
there is a finite set `t` of indices such that, for each `i`, the values of all `f ∈ s` at the
conjugates `g * x i * g⁻¹` are linear combinations of the values at the conjugates `g * x j * g⁻¹`
with `j ∈ t`. The coefficients depend only on `i`: they are the same for all `f ∈ s` and for all
points `g` with values in all algebras.

The reason is that `f (g * x * g⁻¹)` depends on `x` only through the values at `x` of the finitely
many functions in the first tensor factor of the conjugation coaction of `f`. -/
theorem exists_finset_forall_conj_apply_eq_sum {R : Type u} {H : Type v} [CommRing R]
    [IsNoetherianRing R] [CommSemiring H] [_root_.HopfAlgebra R H] {ι : Type*}
    (x : ι → WithConv (H →ₐ[R] R)) (s : Finset H) :
    ∃ t : Finset ι, ∀ i, ∃ c : t → R, ∀ (A : Type w) [CommSemiring A] [Algebra R A]
      (g : WithConv (H →ₐ[R] A)), ∀ f ∈ s,
        (g * AlgHom.mapValue (Algebra.ofId R A) (x i) * g⁻¹).ofConv f =
          ∑ j, c j • (g * AlgHom.mapValue (Algebra.ofId R A) (x j) * g⁻¹).ofConv f := by
  classical
  choose T hT using fun f : H ↦ TensorProduct.exists_finset (conjugationCoactAlgHom R H f)
  obtain ⟨t, ht⟩ := exists_finset_span_image_eq R fun i (p : s.biUnion T) ↦ (x i).ofConv p.val.1
  refine ⟨t, fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun R).mp
    (ht.ge (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨c, fun A _ _ g f hf ↦ ?_⟩
  have key (j : ι) : (g * AlgHom.mapValue (Algebra.ofId R A) (x j) * g⁻¹).ofConv f =
      ∑ p ∈ T f, (x j).ofConv p.1 • g⁻¹.ofConv p.2 := by
    have h := productMap_comp_conjugationCoactAlgHom (AlgHom.mapValue (Algebra.ofId R A) (x j)) g⁻¹
    rw [inv_inv] at h
    rw [← h, AlgHom.comp_apply, hT f, map_sum]
    simp [AlgHom.mapValue_apply, Algebra.smul_def]
  simp only [key, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := congrFun hc ⟨p, Finset.mem_biUnion.mpr ⟨f, hf, hp⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply] at hp'
  rw [← hp', Finset.sum_smul]
  simp only [smul_assoc]

variable (R H) in
/-- The **conjugation-invariant functions** `O(G)^G` on the affine group `G = Spec H`: the
coinvariants of the conjugation comodule algebra. They are the coordinate ring of the conjugation
quotient `G // G`. -/
noncomputable def conjugationInvariants : Subalgebra R H :=
  letI := conjugationComoduleAlgebra (R := R) (H := H)
  ComoduleAlgebra.coinvariants R H H

variable (R H) in
/-- The conjugation invariants are the coinvariants of the conjugation comodule algebra. -/
theorem conjugationInvariants_def :
    conjugationInvariants R H =
      letI := conjugationComoduleAlgebra (R := R) (H := H)
      ComoduleAlgebra.coinvariants R H H :=
  (rfl)

/-- A function is conjugation invariant exactly when the conjugation coaction sends it to
`f ⊗ 1`. -/
theorem mem_conjugationInvariants {f : H} :
    f ∈ conjugationInvariants R H ↔ conjugationCoactAlgHom R H f = f ⊗ₜ[R] 1 := by
  let := conjugationComoduleAlgebra (R := R) (H := H)
  rw [conjugationInvariants_def, ComoduleAlgebra.mem_coinvariants,
    conjugationComoduleAlgebra_coact_apply]

/-- A conjugation invariant is a unit of the invariants exactly when it is a unit of `H`: the
inverse of an invariant unit is again invariant (`TauCeti.ComoduleAlgebra.isUnit_coinvariants_iff`).
-/
theorem isUnit_conjugationInvariants_iff {f : conjugationInvariants R H} :
    IsUnit f ↔ IsUnit (f : H) :=
  letI := conjugationComoduleAlgebra (R := R) (H := H)
  ComoduleAlgebra.isUnit_coinvariants_iff

/-- **An invariant function is constant on conjugacy classes of points**: for every commutative
`R`-algebra `A` and all `A`-points `g` and `x`, `f(g * x * g⁻¹) = f(x)`. -/
theorem conjugationInvariants_apply_conj {f : H} (hf : f ∈ conjugationInvariants R H)
    {A : Type w} [CommSemiring A] [Algebra R A] (g x : WithConv (H →ₐ[R] A)) :
    (g * x * g⁻¹).ofConv f = x.ofConv f := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, inv_inv] using
    BialgHom.apply_eq_of_twoSidedTranslationCoactAlgHom_eq_tmul_one
      (BialgHom.id R H) (BialgHom.id R H) (mem_conjugationInvariants.mp hf) x g⁻¹

/-- **The quotient map is conjugation invariant on points.** Restricting an `A`-point of `G` to
the conjugation-invariant functions, the `A`-point of `G // G` it defines, is constant on
`G(A)`-conjugacy classes. -/
theorem comp_val_conjugationInvariants_conj {A : Type w} [CommSemiring A] [Algebra R A]
    (g x : WithConv (H →ₐ[R] A)) :
    (g * x * g⁻¹).ofConv.comp (conjugationInvariants R H).val =
      x.ofConv.comp (conjugationInvariants R H).val :=
  AlgHom.ext fun f ↦ conjugationInvariants_apply_conj f.property g x

/-- A function is conjugation invariant exactly when it is constant on conjugacy classes of
points with values in every commutative `R`-algebra in the universe of `H`. -/
theorem mem_conjugationInvariants_iff_forall_conj {f : H} :
    f ∈ conjugationInvariants R H ↔
      ∀ (A : Type v) [CommSemiring A] [Algebra R A] (g x : WithConv (H →ₐ[R] A)),
        (g * x * g⁻¹).ofConv f = x.ofConv f := by
  refine ⟨fun hf A _ _ g x ↦ conjugationInvariants_apply_conj hf g x, fun h ↦ ?_⟩
  apply mem_conjugationInvariants.mpr
  apply (BialgHom.twoSidedTranslationCoactAlgHom_eq_tmul_one_iff
    (BialgHom.id R H) (BialgHom.id R H)).mpr
  intro A _ _ x g
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, inv_inv] using h A g⁻¹ x

/-- The conjugation invariants are also the invariants of the left conjugation coaction
`TauCeti.HopfAlgebra.conjugationAlgHom`, whose conjugating variable comes first. -/
theorem mem_conjugationInvariants_iff_conjugationAlgHom {f : H} :
    f ∈ conjugationInvariants R H ↔
      conjugationAlgHom (R := R) (H := H) f = (1 : H) ⊗ₜ[R] f := by
  rw [mem_conjugationInvariants_iff_forall_conj]
  refine ⟨fun h ↦ ?_, fun h A _ _ g x ↦ ?_⟩
  · have hc := h (H ⊗[R] H) (toConv Algebra.TensorProduct.includeLeft)
      (toConv Algebra.TensorProduct.includeRight)
    rw [← ofConv_toConv (conjugationAlgHom (R := R) (H := H)), toConv_conjugationAlgHom]
    simpa [Bialgebra.TensorProduct.includeLeft_toAlgHom,
      Bialgebra.TensorProduct.includeRight_toAlgHom] using hc
  · have hc := AlgHom.congr_fun
      (productMap_comp_conjugationAlgHom (R := R) (H := H) g x) f
    rw [AlgHom.comp_apply, h] at hc
    simpa using hc.symm

variable (R H) in
/-- **The conjugation-invariant functions are the class functions**: the coinvariants of the right
conjugation coaction are the equalizer `TauCeti.HopfAlgebra.classFunctions` of the left
conjugation coordinate map and the second-factor inclusion. -/
theorem conjugationInvariants_eq_classFunctions :
    conjugationInvariants R H = classFunctions R H :=
  SetLike.ext fun _ ↦
    mem_conjugationInvariants_iff_conjugationAlgHom.trans mem_classFunctions_iff.symm

/-- **Conjugate functionals agree on class functions.** For a linear map `φ : H → B` with values in
a commutative algebra, a `B`-valued point `g` and a class function `f`, the convolution product
`g * φ * g⁻¹` takes the same value at `f` as `φ`. For a point `φ` this is
`TauCeti.HopfAlgebra.apply_mul_mul_inv_of_mem_classFunctions`. -/
theorem convMul_convMul_inv_apply_of_mem_classFunctions {B : Type w} [CommSemiring B]
    [Algebra R B] (φ : WithConv (H →ₗ[R] B)) (g : WithConv (H →ₐ[R] B)) {f : H}
    (hf : f ∈ classFunctions R H) :
    (toConv g.ofConv.toLinearMap * φ * toConv (g⁻¹).ofConv.toLinearMap).ofConv f =
      φ.ofConv f := by
  have h := LinearMap.congr_fun (congrArg ofConv
    (toConv_mulTensor_comp_conjugationCoactAlgHom φ g⁻¹)) f
  rw [inv_inv] at h
  rw [← h, ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    mem_conjugationInvariants.mp (conjugationInvariants_eq_classFunctions R H ▸ hf)]
  simp

end HopfAlgebra

end TauCeti
