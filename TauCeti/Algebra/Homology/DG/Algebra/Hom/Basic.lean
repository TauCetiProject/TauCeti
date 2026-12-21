/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.NonUnital
public import TauCeti.Algebra.GradedFunLike
public import TauCeti.RingTheory.GradedAlgebra.AlgHom

/-!
# Morphisms of differential graded algebras

A morphism of differential graded algebras is a graded algebra homomorphism that commutes with the
differentials.  This file bundles those maps as `TauCeti.DGAlgHom` and supplies their
extensionality, identity, composition, and inverse API; the induced maps on cycles and cohomology
are built on top of it in `TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology`.

For unital DG algebras, forgetting preservation of the unit gives a nonunital DG algebra morphism.
This forgetful operation preserves identities and composition.

DG algebra laws descend along surjective graded algebra maps commuting with the specified
differentials, since each homogeneous target element has a homogeneous preimage.

## Main definitions

* `TauCeti.DGAlgHom`: a graded algebra homomorphism commuting with the differentials.
* `TauCeti.DGAlgHom.id` and `TauCeti.DGAlgHom.comp`: the identity morphism and the composition of
  two morphisms of differential graded algebras.
* `TauCeti.DGAlgHom.inverse`: the inverse of a bijective DG algebra morphism, as a DG algebra
  morphism.
* `TauCeti.DGAlgHom.toNonUnitalDGAlgHom`: forget that a DG algebra morphism preserves units.
* `TauCeti.IsDGAlgebra.of_surjective`: descent of the DG laws along a surjective graded map.

## References

* B. Keller, *Deriving DG categories*, Section 1.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

namespace TauCeti

universe uR uA uB uC

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}

/-- A morphism of differential graded algebras: a degree-zero graded algebra homomorphism that
commutes with the differentials. -/
structure DGAlgHom (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    extends 𝒜 →ₐᵍ[R] ℬ where
  /-- A DG algebra morphism commutes with the differentials. -/
  map_d' (a : A) : dB (toGradedAlgHom a) = toGradedAlgHom (dA a)

namespace IsDGAlgebra

/-- DG algebra laws descend along a surjective graded algebra map commuting with the
specified differentials. No separate surjectivity hypothesis on the graded pieces is needed. -/
theorem of_surjective (h : IsDGAlgebra 𝒜 dA) (φ : 𝒜 →ₐᵍ[R] ℬ)
    (hφ : Function.Surjective φ) (hd : ∀ a, dB (φ a) = φ (dA a)) : IsDGAlgebra ℬ dB where
  map_mem {p} {b} hb := by
    obtain ⟨a, ha, rfl⟩ := hφ.exists_mem_eq_of_graded hb
    rw [hd]
    exact φ.map_mem (h.map_mem ha)
  sq_zero b := by
    obtain ⟨a, rfl⟩ := hφ b
    rw [hd, hd, h.sq_zero, map_zero]
  leibniz {p} {b} hb c := by
    obtain ⟨a, ha, rfl⟩ := hφ.exists_mem_eq_of_graded hb
    obtain ⟨c, rfl⟩ := hφ c
    rw [← map_mul, hd, h.leibniz ha]
    simp only [map_add, map_mul, Units.smul_def, map_zsmul, ← hd]

end IsDGAlgebra

namespace DGAlgHom

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {hC : IsDGAlgebra 𝒞 dC}

/-- Lift an algebra homomorphism to trivially graded DG algebras with zero differential. -/
def _root_.AlgHom.toTriviallyGradedDGAlgHom (f : A →ₐ[R] B) :
    DGAlgHom (isDGAlgebra_zero (trivialGrading R A)) (isDGAlgebra_zero (trivialGrading R B)) where
  toAlgHom := f
  map_mem := by
    intro p a ha
    rcases (mem_trivialGrading_iff R A).1 ha with rfl | rfl <;> simp
  map_d' _ := (map_zero f).symm

@[simp]
theorem _root_.AlgHom.toTriviallyGradedDGAlgHom_toAlgHom (f : A →ₐ[R] B) :
    f.toTriviallyGradedDGAlgHom.toGradedAlgHom.toAlgHom = f := (rfl)

/-- Two DG algebra morphisms are equal if their underlying graded algebra homomorphisms are equal.
-/
theorem toGradedAlgHom_injective :
    Function.Injective (toGradedAlgHom : DGAlgHom hA hB → 𝒜 →ₐᵍ[R] ℬ) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  cases h
  rfl

instance : FunLike (DGAlgHom hA hB) A B where
  coe f := f.toGradedAlgHom
  coe_injective _f _g h := toGradedAlgHom_injective <| GradedAlgHom.ext fun a => congrFun h a

instance : GradedFunLike (DGAlgHom hA hB) 𝒜 ℬ where
  map_mem f := f.toGradedAlgHom.map_mem

instance : AlgHomClass (DGAlgHom hA hB) R A B where
  map_add f := f.toGradedAlgHom.map_add
  map_zero f := f.toGradedAlgHom.map_zero
  map_mul f := f.toGradedAlgHom.map_mul
  map_one f := f.toGradedAlgHom.map_one
  commutes f := f.toGradedAlgHom.commutes

instance : CoeOut (DGAlgHom hA hB) (𝒜 →ₐᵍ[R] ℬ) := ⟨toGradedAlgHom⟩

@[simp]
theorem coe_toGradedAlgHom (f : DGAlgHom hA hB) : ⇑f.toGradedAlgHom = f := rfl

@[simp]
theorem coe_mk (f : 𝒜 →ₐᵍ[R] ℬ) (hf) : ⇑(DGAlgHom.mk f hf : DGAlgHom hA hB) = f := rfl

@[simp]
theorem _root_.AlgHom.toTriviallyGradedDGAlgHom_apply (f : A →ₐ[R] B) (a : A) :
    f.toTriviallyGradedDGAlgHom a = f a := (rfl)

/-- Two DG algebra morphisms are equal if they agree on every element. -/
@[ext]
theorem ext {f g : DGAlgHom hA hB} (h : ∀ a, f a = g a) : f = g :=
  toGradedAlgHom_injective <| GradedAlgHom.ext h

/-- A DG algebra morphism commutes with the differentials. -/
@[simp]
theorem map_d (f : DGAlgHom hA hB) (a : A) : dB (f a) = f (dA a) :=
  f.map_d' a

/-- The identity morphism of a differential graded algebra. -/
protected def id (hA : IsDGAlgebra 𝒜 dA) : DGAlgHom hA hA where
  toGradedAlgHom := GradedAlgHom.id R 𝒜
  map_d' _ := rfl

@[simp]
theorem id_toGradedAlgHom (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgHom.id hA).toGradedAlgHom = GradedAlgHom.id R 𝒜 := (rfl)

@[simp]
theorem coe_id (hA : IsDGAlgebra 𝒜 dA) : ⇑(DGAlgHom.id hA) = _root_.id := (rfl)

@[simp]
theorem id_apply (hA : IsDGAlgebra 𝒜 dA) (a : A) : DGAlgHom.id hA a = a :=
  congrFun (coe_id hA) a

/-- Composition of morphisms of differential graded algebras. -/
def comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) : DGAlgHom hA hC where
  toGradedAlgHom := g.toGradedAlgHom.comp f.toGradedAlgHom
  map_d' a := by
    rw [GradedAlgHom.comp_apply, GradedAlgHom.comp_apply, g.map_d', f.map_d']

@[simp]
theorem comp_toGradedAlgHom (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).toGradedAlgHom = g.toGradedAlgHom.comp f.toGradedAlgHom := (rfl)

@[simp]
theorem coe_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) : ⇑(g.comp f) = g ∘ f := (rfl)

@[simp]
theorem comp_apply (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) (a : A) :
    g.comp f a = g (f a) :=
  congrFun (coe_comp g f) a

@[simp]
theorem comp_id (f : DGAlgHom hA hB) : f.comp (DGAlgHom.id hA) = f := by
  ext a
  rw [comp_apply, id_apply]

@[simp]
theorem id_comp (f : DGAlgHom hA hB) : (DGAlgHom.id hB).comp f = f := by
  ext a
  rw [comp_apply, id_apply]

/-- Composition of morphisms of differential graded algebras is associative. -/
@[simp]
theorem comp_assoc {D : Type*} [Ring D] [Algebra R D]
    {𝒟 : ℤ → Submodule R D} [GradedAlgebra 𝒟] {dD : D →ₗ[R] D}
    {hD : IsDGAlgebra 𝒟 dD} (k : DGAlgHom hC hD) (g : DGAlgHom hB hC)
    (f : DGAlgHom hA hB) : (k.comp g).comp f = k.comp (g.comp f) := by
  ext a
  simp only [comp_apply]

/-- A bijective morphism undoes the inverse of its underlying algebra equivalence: the
statement of `AlgEquiv.ofBijective_apply_symm_apply` with the coercion of the DG morphism. -/
private theorem apply_ofBijective_symm_apply (f : DGAlgHom hA hB) (hf : Function.Bijective f)
    (b : B) : f ((AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm b) = b :=
  AlgEquiv.ofBijective_apply_symm_apply (f.toGradedAlgHom : A →ₐ[R] B) hf b

/-- The inverse of a bijective morphism of differential graded algebras, as a morphism of
differential graded algebras. -/
noncomputable def inverse (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    DGAlgHom hB hA where
  toAlgHom := (AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm
  map_mem {_ b} hb := (Graded.map_mem_iff_of_injective f hf.1).1 <| by
    change f ((AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm b) ∈ _
    rwa [apply_ofBijective_symm_apply]
  map_d' b := hf.1 <| by
    change f (dA ((AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm b)) =
      f ((AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm (dB b))
    rw [← f.map_d, apply_ofBijective_symm_apply, apply_ofBijective_symm_apply]

/-- A bijective morphism undoes its inverse. -/
@[simp]
theorem apply_inverse_apply (f : DGAlgHom hA hB) (hf : Function.Bijective f) (b : B) :
    f (f.inverse hf b) = b :=
  f.apply_ofBijective_symm_apply hf b

/-- The inverse of a bijective morphism undoes it. -/
@[simp]
theorem inverse_apply_apply (f : DGAlgHom hA hB) (hf : Function.Bijective f) (a : A) :
    f.inverse hf (f a) = a :=
  (AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm_apply_apply a

/-- A bijective morphism composed with its inverse is the identity of the target. -/
@[simp]
theorem comp_inverse (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    f.comp (f.inverse hf) = DGAlgHom.id hB := by
  ext b
  rw [comp_apply, apply_inverse_apply, id_apply]

/-- The inverse of a bijective morphism composed with it is the identity of the source. -/
@[simp]
theorem inverse_comp (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    (f.inverse hf).comp f = DGAlgHom.id hA := by
  ext a
  rw [comp_apply, inverse_apply_apply, id_apply]

/-- The inverse of a bijective morphism is bijective. -/
theorem bijective_inverse (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    Function.Bijective (f.inverse hf) :=
  (AlgEquiv.ofBijective (f.toGradedAlgHom : A →ₐ[R] B) hf).symm.bijective

end DGAlgHom

/-! ### Forgetting units -/

namespace DGAlgHom

variable {A' : Type uA} {B' : Type uB}
  [Ring A'] [Algebra R A'] [Ring B'] [Algebra R B']
  {𝒜' : ℤ → Submodule R A'} {ℬ' : ℤ → Submodule R B'}
  [GradedAlgebra 𝒜'] [GradedAlgebra ℬ']
  {dA' : A' →ₗ[R] A'} {dB' : B' →ₗ[R] B'}
  {hA' : IsDGAlgebra 𝒜' dA'} {hB' : IsDGAlgebra ℬ' dB'}

/-- Forget that a morphism of unital DG algebras preserves units. -/
def toNonUnitalDGAlgHom (f : DGAlgHom hA' hB') :
    NonUnitalDGAlgHom hA'.toIsNonUnitalDGAlgebra hB'.toIsNonUnitalDGAlgebra where
  toNonUnitalAlgHom := f.toGradedAlgHom.toAlgHom.toNonUnitalAlgHom
  map_mem' := f.map_mem
  map_d' := f.map_d

/-- Forgetting units does not change the value of a DG algebra morphism. -/
@[simp]
theorem toNonUnitalDGAlgHom_apply (f : DGAlgHom hA' hB') (a : A') :
    f.toNonUnitalDGAlgHom a = f a := (rfl)

@[simp]
theorem coe_toNonUnitalDGAlgHom (f : DGAlgHom hA' hB') : ⇑f.toNonUnitalDGAlgHom = f :=
  funext f.toNonUnitalDGAlgHom_apply

/-- Forgetting units sends the identity unital DG algebra morphism to the nonunital identity. -/
@[simp]
theorem toNonUnitalDGAlgHom_id (hA' : IsDGAlgebra 𝒜' dA') :
    (DGAlgHom.id hA').toNonUnitalDGAlgHom =
      NonUnitalDGAlgHom.id hA'.toIsNonUnitalDGAlgebra := by
  ext a
  simp only [toNonUnitalDGAlgHom_apply, DGAlgHom.id_apply, NonUnitalDGAlgHom.id_apply]

/-- Forgetting units preserves composition of DG algebra morphisms. -/
@[simp]
theorem toNonUnitalDGAlgHom_comp {C' : Type uC} [Ring C'] [Algebra R C']
    {𝒞' : ℤ → Submodule R C'} [GradedAlgebra 𝒞']
    {dC' : C' →ₗ[R] C'} {hC' : IsDGAlgebra 𝒞' dC'}
    (g : DGAlgHom hB' hC') (f : DGAlgHom hA' hB') :
    (g.comp f).toNonUnitalDGAlgHom =
      g.toNonUnitalDGAlgHom.comp f.toNonUnitalDGAlgHom := by
  ext a
  simp only [toNonUnitalDGAlgHom_apply, DGAlgHom.comp_apply, NonUnitalDGAlgHom.comp_apply]

end DGAlgHom

end TauCeti
