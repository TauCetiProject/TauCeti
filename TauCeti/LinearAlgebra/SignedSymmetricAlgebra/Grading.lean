/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.RingQuot
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.Algebra.GradedMonoid

/-!
# The input-degree grading of the signed symmetric algebra

The images of the input-degree pieces of the tensor algebra form an internal grading of
`TauCeti.SignedSym G` over any commutative semiring `ι` equipped with `Module ι (Additive ℤˣ)`
(such as `ℤ` or `ZMod 2`). Equivalently, its degree-`p` piece is spanned by words of homogeneous
generators whose degrees sum to `p`. Homogeneous induction retains this total input degree.
Multiplication adds degrees, generators preserve parity, and a degree-preserving (or
coarsened-degree-compatible) linear map satisfying the Koszul relations extends homogeneously, in
particular to a graded algebra map.

The construction of the free supercommutative algebra follows J. Pardon,
*Contact homology and virtual fundamental cycles*, equation (1.1). Grading descent uses
`TwoSidedIdeal.homogeneous_span` and `TauCeti.GradedAlgebra.isInternal_quotientPiece`, transported
back to the actual `RingQuot` carrier by Mathlib's first isomorphism theorem. The grading and
its universal property require no basis, flatness, or restriction on the characteristic.
-/

public section

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]
section General

variable {ι : Type*} [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)]

namespace SignedSym

variable (G : InternalGrading R V ι)

/-- The Koszul relation ideal is homogeneous for tensor input degree. -/
theorem isHomogeneous_ker_quotient :
    (RingHom.ker (quotient G : _ →+* SignedSym G)).IsHomogeneous (tensorAlgebraPiece G) := by
  apply RingQuot.isHomogeneous_ker_mkAlgHom
  intro a b hab
  cases hab with
  | swap p q x y hx hy =>
    refine ⟨p + q, Submodule.sub_mem _
      (SetLike.mul_mem_graded (ι_mem_tensorAlgebraPiece G hx)
        (ι_mem_tensorAlgebraPiece G hy)) ?_⟩
    exact Submodule.smul_of_tower_mem _ ((-1 : ℤˣ) ^ (p * q)) (by
      simpa only [add_comm] using SetLike.mul_mem_graded
        (ι_mem_tensorAlgebraPiece G hy) (ι_mem_tensorAlgebraPiece G hx))

end SignedSym

/-- The degree-`p` piece of the signed symmetric algebra: the image of the input-degree-`p`
piece of the tensor algebra. -/
def signedSymPiece (G : InternalGrading R V ι) (p : ι) :
    Submodule R (SignedSym G) :=
  (tensorAlgebraPiece G p).map (SignedSym.quotient G).toLinearMap

variable (G : InternalGrading R V ι)

/-- The piece is the image under the canonical tensor-algebra quotient map. -/
theorem signedSymPiece_def (p : ι) :
    signedSymPiece G p = (tensorAlgebraPiece G p).map (SignedSym.quotient G).toLinearMap := (rfl)

/-- A homogeneous class has a tensor representative of the same input degree. -/
@[simp]
theorem mem_signedSymPiece_iff {p : ι} {a : SignedSym G} :
    a ∈ signedSymPiece G p ↔
      ∃ x ∈ tensorAlgebraPiece G p, SignedSym.quotient G x = a :=
  Submodule.mem_map

/-- The quotient map preserves input degree. -/
theorem quotient_mem_signedSymPiece {p : ι} {x : TensorAlgebra R V}
    (hx : x ∈ tensorAlgebraPiece G p) :
    SignedSym.quotient G x ∈ signedSymPiece G p :=
  (mem_signedSymPiece_iff G).2 ⟨x, hx, rfl⟩

/-- A homogeneous generator retains its degree in the signed symmetric algebra. -/
theorem generator_mem_signedSymPiece {p : ι} {x : V} (hx : x ∈ G.piece p) :
    SignedSym.generator G x ∈ signedSymPiece G p := by
  simpa only [SignedSym.quotient_ι] using
    quotient_mem_signedSymPiece G (ι_mem_tensorAlgebraPiece G hx)

/-- A homogeneous piece is spanned by words in homogeneous generators of the indicated total
degree. The empty word is allowed, with total degree zero. -/
theorem signedSymPiece_eq_span (p : ι) :
    signedSymPiece G p = Submodule.span R {a | ∃ (n : ℕ) (d : Fin n → ι) (x : Fin n → V),
      (∀ i, x i ∈ G.piece (d i)) ∧ ∑ i, d i = p ∧
        a = (List.ofFn fun i => SignedSym.generator G (x i)).prod} := by
  rw [signedSymPiece_def, tensorAlgebraPiece_eq_span, Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨n, d, x, hx, hd, rfl⟩, rfl⟩
    exact ⟨n, d, x, hx, hd, SignedSym.quotient_tprod G x⟩
  · rintro ⟨n, d, x, hx, hd, rfl⟩
    exact ⟨TensorAlgebra.tprod R V n x, ⟨n, d, x, hx, hd, rfl⟩,
      SignedSym.quotient_tprod G x⟩

namespace SignedSym

/-- Induction on homogeneous expressions in the signed symmetric algebra, keeping track of
input degree. The zero and addition steps take place in each fixed degree. -/
@[elab_as_elim]
theorem homogeneous_induction {P : ι → SignedSym G → Prop}
    (one : P 0 1)
    (generator : ∀ (p : ι) (x : V), x ∈ G.piece p → P p (SignedSym.generator G x))
    (mul : ∀ (p q : ι) (a b : SignedSym G), P p a → P q b → P (p + q) (a * b))
    (zero : ∀ p, P p 0)
    (add : ∀ (p : ι) (a b : SignedSym G), P p a → P p b → P p (a + b))
    (smul : ∀ (p : ι) (r : R) (a : SignedSym G), P p a → P p (r • a))
    {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p) : P p a := by
  rw [signedSymPiece_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n, d, x, hx, rfl, rfl⟩ := ha
    induction n with
    | zero => simpa using one
    | succ n ih =>
      simpa only [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons] using
        mul (d 0) (∑ i : Fin n, d i.succ) _ _ (generator _ _ (hx 0))
          (ih (fun i => d i.succ) (fun i => x i.succ) (fun i => hx i.succ))
  | zero => exact zero p
  | add a b _ _ ha hb => exact add p a b ha hb
  | smul r a _ ha => exact smul p r a ha

end SignedSym

/-- The input-degree pieces of the signed symmetric algebra form an internal direct sum. -/
theorem isInternal_signedSymPiece : DirectSum.IsInternal (signedSymPiece G) := by
  rw [funext (signedSymPiece_def G)]
  -- `convert!` identifies the additive instances from `RingQuot` and its semiring.
  convert! GradedAlgebra.isInternal_map (tensorAlgebraPiece G) (SignedSym.quotient G)
    (SignedSym.quotient_surjective G) (SignedSym.isHomogeneous_ker_quotient G) using 1

/-- Multiplication adds input degrees in the signed symmetric algebra. -/
instance : SetLike.GradedMonoid (signedSymPiece G) where
  one_mem := by
    simpa only [map_one] using quotient_mem_signedSymPiece G
      (SetLike.GradedOne.one_mem (A := tensorAlgebraPiece G))
  mul_mem i j a b ha hb := by
    obtain ⟨x, hx, rfl⟩ := (mem_signedSymPiece_iff G).mp ha
    obtain ⟨y, hy, rfl⟩ := (mem_signedSymPiece_iff G).mp hb
    simpa only [map_mul] using quotient_mem_signedSymPiece G (SetLike.mul_mem_graded hx hy)

/-- The signed symmetric algebra is internally graded by input degree. -/
noncomputable instance : GradedAlgebra (signedSymPiece G) :=
  (isInternal_signedSymPiece G).gradedAlgebra

/-- The tensor-algebra quotient map has degree zero. -/
theorem isHomogeneous_signedSymQuotient :
    LinearMap.IsHomogeneous (SignedSym.quotient G).toLinearMap
      (tensorAlgebraPiece G) (signedSymPiece G) 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx => by
    simpa only [add_zero, AlgHom.toLinearMap_apply] using quotient_mem_signedSymPiece G hx

/-- Homogeneous projection commutes with the tensor-algebra quotient map. -/
@[simp]
theorem decompose_signedSymQuotient (x : TensorAlgebra R V) (p : ι) :
    (DirectSum.decompose (signedSymPiece G) (SignedSym.quotient G x) p : SignedSym G) =
      SignedSym.quotient G
        (DirectSum.decompose (tensorAlgebraPiece G) x p : TensorAlgebra R V) :=
  (DirectSum.map_decompose_shift (tensorAlgebraPiece G) (signedSymPiece G)
    (SignedSym.quotient G).toLinearMap.toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ quotient_mem_signedSymPiece G hx) p x).symm

/-- The generator map has degree zero for the input-degree grading. -/
theorem isHomogeneous_signedSymGenerator :
    LinearMap.IsHomogeneous (SignedSym.generator G) G.piece (signedSymPiece G) 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx => by
    simpa only [add_zero] using generator_mem_signedSymPiece G hx

/-- The degree-`p` component of a generator is the generator of its degree-`p` component. -/
@[simp]
theorem decompose_signedSymGenerator (x : V) (p : ι) :
    (DirectSum.decompose (signedSymPiece G) (SignedSym.generator G x) p : SignedSym G) =
      SignedSym.generator G (DirectSum.decompose G.piece x p : V) :=
  (DirectSum.map_decompose_shift G.piece (signedSymPiece G)
    (SignedSym.generator G).toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ generator_mem_signedSymPiece G hx) p x).symm

namespace SignedSym

/-- The canonical generator map preserves coarsened pieces along any index map. -/
theorem generator_mem_coarsenGrading {κ : Type*} (f : ι → κ) {k : κ} {x : V}
    (hx : x ∈ coarsenGrading G.piece f k) :
    generator G x ∈ coarsenGrading (signedSymPiece G) f k := by
  have hle : coarsenGrading G.piece f k ≤
      (coarsenGrading (signedSymPiece G) f k).comap (generator G) :=
    coarsenGrading_le_iff.2 fun _ hp _ hy ↦ by
      simpa only [Submodule.mem_comap, ← hp] using
        mem_coarsenGrading_of_mem f (generator_mem_signedSymPiece G hy)
  exact hle hx

variable {A : Type w} [Ring A] [Algebra R A]
variable (𝒜 : ι → Submodule R A)

/-- The universal extension preserves input degree when its generator assignment does. -/
theorem isHomogeneous_lift [SetLike.GradedMonoid 𝒜] (f : V →ₗ[R] A)
    (hr : ∀ (p q : ι) (x y : V), x ∈ G.piece p → y ∈ G.piece q →
      f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x))
    (hf : LinearMap.IsHomogeneous f G.piece 𝒜 0) :
    LinearMap.IsHomogeneous (lift G f hr).toLinearMap (signedSymPiece G) 𝒜 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p a ha => ?_
  obtain ⟨x, hx, rfl⟩ := (mem_signedSymPiece_iff G).mp ha
  simpa only [AlgHom.toLinearMap_apply, lift_quotient] using
    (isHomogeneous_tensorAlgebraLift G 𝒜 hf).map_mem hx

variable {G} in
/-- The augmentation vanishes on every nonzero degree. -/
theorem augmentation_eq_zero_of_mem_signedSymPiece {p : ι} (hp : p ≠ 0)
    {a : SignedSym G} (ha : a ∈ signedSymPiece G p) : augmentation G a = 0 := by
  -- The zero assignment preserves degree. Its extension projects onto the scalars.
  let f := (Algebra.ofId R (SignedSym G)).comp (augmentation G)
  have hf : f = lift G 0 (by simp [Units.smul_def]) :=
    lift_unique G _ _ _ (by simp [f])
  have hm : LinearMap.IsHomogeneous f.toLinearMap (signedSymPiece G) (signedSymPiece G) 0 := by
    rw [hf]
    exact isHomogeneous_lift G _ _ _ (LinearMap.isHomogeneous_def.2 fun _ _ _ ↦
      Submodule.zero_mem _)
  have hx : algebraMap R _ (augmentation G a) ∈ signedSymPiece G p := by
    simpa only [add_zero, f, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.ofId_apply]
      using hm.map_mem ha
  have h₀ : algebraMap R _ (augmentation G a) ∈ signedSymPiece G 0 :=
    SetLike.algebraMap_mem_graded _ _
  apply algebraMap_injective G
  rw [map_zero, ← DirectSum.decompose_of_mem_same (signedSymPiece G) hx,
    DirectSum.decompose_of_mem_ne _ h₀ hp.symm]

/-- The universal extension is homogeneous of degree zero for a grading `ℬ` along an additive
homomorphism `φ` from `ι` to `κ` when each degree-`p` generator maps into `ℬ (φ p)`. -/
theorem isHomogeneous_lift_coarsenGrading {κ : Type*} {F : Type*} [AddMonoid κ]
    [FunLike F ι κ] [AddMonoidHomClass F ι κ]
    (φ : F) (ℬ : κ → Submodule R A) [SetLike.GradedMonoid ℬ] (f : V →ₗ[R] A)
    (hr : ∀ (p q : ι) (x y : V), x ∈ G.piece p → y ∈ G.piece q →
      f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x))
    (hf : ∀ (p : ι) {x : V}, x ∈ G.piece p → f x ∈ ℬ (φ p)) :
    LinearMap.IsHomogeneous (lift G f hr).toLinearMap
      (coarsenGrading (signedSymPiece G) φ) ℬ 0 := by
  have := SetLike.GradedMonoid.comp ℬ φ
  have hlift := isHomogeneous_lift G (ℬ ∘ φ) f hr
    (LinearMap.isHomogeneous_def.2 fun p _ hx => by
      simpa only [Function.comp_apply, add_zero] using hf p hx)
  refine LinearMap.isHomogeneous_def.2 fun k a ha => ?_
  have hle : coarsenGrading (signedSymPiece G) φ k ≤
      (ℬ (k + 0)).comap (lift G f hr).toLinearMap :=
    coarsenGrading_le_iff.2 fun p hp _ hb => by
      simpa only [Submodule.mem_comap, Function.comp_apply, add_zero, hp] using hlift.map_mem hb
  exact hle ha

variable [GradedAlgebra 𝒜]

/-- The graded universal extension of a degree-preserving generator assignment satisfying
the Koszul relations. Its underlying algebra map is `SignedSym.lift`. -/
noncomputable def gradedLift (f : V →ₗ[R] A)
    (hr : ∀ (p q : ι) (x y : V), x ∈ G.piece p → y ∈ G.piece q →
      f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x))
    (hf : LinearMap.IsHomogeneous f G.piece 𝒜 0) : signedSymPiece G →ₐᵍ[R] 𝒜 where
  toAlgHom := lift G f hr
  map_mem hx := by
    simpa only [add_zero, AlgHom.toLinearMap_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using (isHomogeneous_lift G 𝒜 f hr hf).map_mem hx

@[simp]
theorem gradedLift_toAlgHom (f : V →ₗ[R] A) (hr hf) :
    (gradedLift G 𝒜 f hr hf).toAlgHom = lift G f hr := (rfl)

/-- The graded lift extends the given assignment on every generator. -/
@[simp]
theorem gradedLift_generator (f : V →ₗ[R] A) (hr hf) (x : V) :
    gradedLift G 𝒜 f hr hf (generator G x) = f x :=
  lift_generator G f hr x

variable {G 𝒜} in
/-- Graded algebra maps out of the signed symmetric algebra are determined by generators. -/
@[ext]
theorem gradedHom_ext {φ ψ : signedSymPiece G →ₐᵍ[R] 𝒜}
    (h : ∀ x, φ (generator G x) = ψ (generator G x)) : φ = ψ := by
  have hφψ : φ.toAlgHom = ψ.toAlgHom := hom_ext G h
  exact GradedAlgHom.ext fun a => DFunLike.congr_fun hφψ a

/-- The degree-preserving extension is unique among graded algebra maps. -/
theorem gradedLift_unique (f : V →ₗ[R] A) (hr hf) (φ : signedSymPiece G →ₐᵍ[R] 𝒜)
    (hφ : ∀ x, φ (generator G x) = f x) : φ = gradedLift G 𝒜 f hr hf := by
  apply gradedHom_ext
  simpa only [gradedLift_generator] using hφ

section Map

variable {W : Type*} [AddCommGroup W] [Module R W] (H : InternalGrading R W ι)

/-- Functorial maps induced by degree-preserving linear maps preserve the quotient grading. -/
theorem isHomogeneous_map (f : V →ₗ[R] W)
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) :
    LinearMap.IsHomogeneous (map G H f hf).toLinearMap
      (signedSymPiece G) (signedSymPiece H) 0 := by
  have hr : ∀ (p q : ι) (x y : V), x ∈ G.piece p → y ∈ G.piece q →
      (generator H).comp f x * (generator H).comp f y =
        ((-1 : ℤˣ) ^ (p * q)) • ((generator H).comp f y * (generator H).comp f x) := by
    intro p q x y hx hy
    exact generator_mul_generator H
      (by simpa only [add_zero] using hf.map_mem hx)
      (by simpa only [add_zero] using hf.map_mem hy)
  rw [lift_unique G ((generator H).comp f) hr (map G H f hf) (map_generator G H f hf)]
  apply isHomogeneous_lift
  simpa only [add_zero] using (isHomogeneous_signedSymGenerator H).comp hf

/-- A degree-preserving linear map induces a graded algebra map of signed symmetric algebras.
Its underlying algebra map is `SignedSym.map`. -/
noncomputable def gradedMap (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) :
    signedSymPiece G →ₐᵍ[R] signedSymPiece H where
  toAlgHom := map G H f hf
  map_mem hx := by
    simpa only [add_zero, AlgHom.toLinearMap_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using (isHomogeneous_map G H f hf).map_mem hx

@[simp]
theorem gradedMap_toAlgHom (f : V →ₗ[R] W) (hf) :
    (gradedMap G H f hf).toAlgHom = map G H f hf := (rfl)

@[simp]
theorem gradedMap_apply (f : V →ₗ[R] W) (hf) (a : SignedSym G) :
    gradedMap G H f hf a = map G H f hf a := (rfl)

end Map

end SignedSym

end General

section Int

namespace SignedSym

/-- The canonical generator map preserves parity. -/
theorem generator_mem_parityGrading (G : InternalGrading R V ℤ) {k : ZMod 2} {x : V}
    (hx : x ∈ parityGrading G.piece k) :
    generator G x ∈ parityGrading (signedSymPiece G) k :=
  generator_mem_coarsenGrading G (Int.castAddHom (ZMod 2)) hx

end SignedSym

end Int

end TauCeti
