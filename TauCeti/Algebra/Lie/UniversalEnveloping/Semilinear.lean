/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Enveloping algebras and semilinear maps of Lie algebras

Let `τ : R → S` be a homomorphism of commutative rings, `L` a Lie algebra over `R` and `M` a Lie
algebra over `S`. A `τ`-semilinear map `L → M` that preserves brackets induces a homomorphism of
rings `U_R(L) → U_S(M)`, semilinear for `τ`. For `τ` the identity it is
`TauCeti.UniversalEnvelopingAlgebra.map`.

The case of interest is the conjugation of a complex Lie algebra with respect to a real form. Its
extension to the enveloping algebra, followed by the antipode, is the formal adjoint of the
operators of a representation with an invariant Hermitian form.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.mapSemilinear`: the induced homomorphism of rings.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.mapSemilinear_ι` and
  `TauCeti.UniversalEnvelopingAlgebra.mapSemilinear_algebraMap`: its values on generators and
  scalars.
* `TauCeti.UniversalEnvelopingAlgebra.mapSemilinear_mem_center`: if the map of Lie algebras is
  surjective, the centre is mapped into the centre.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S L M : Type*} [CommRing R] [CommRing S] {τ : R →+* S} [LieRing L] [LieAlgebra R L]
  [LieRing M] [LieAlgebra S M]

open _root_.UniversalEnvelopingAlgebra (ι)

variable (M τ) in
/-- `U_S(M)` as an algebra over `R` through `τ`. -/
private abbrev restrictAlgebra : Algebra R (_root_.UniversalEnvelopingAlgebra S M) :=
  Algebra.compHom _ τ

/-- The homomorphism of rings `U_R(L) → U_S(M)` induced by a `τ`-semilinear map `f : L → M`
preserving brackets. -/
noncomputable def mapSemilinear (f : L →ₛₗ[τ] M) (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) :
    _root_.UniversalEnvelopingAlgebra R L →+* _root_.UniversalEnvelopingAlgebra S M :=
  letI := restrictAlgebra M τ
  (_root_.UniversalEnvelopingAlgebra.lift R
    { toFun := fun x ↦ ι S (f x)
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun r x ↦ by
        rw [map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
        rfl
      map_lie' := fun {x y} ↦ by simp only [hf, LieHom.map_lie] }).toRingHom

variable (f : L →ₛₗ[τ] M) (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆)

/-- The induced homomorphism is `f` on the canonical generators. -/
theorem mapSemilinear_ι (x : L) : mapSemilinear f hf (ι R x) = ι S (f x) :=
  letI := restrictAlgebra M τ
  _root_.UniversalEnvelopingAlgebra.lift_ι_apply R _ x

/-- The `simp`-normal form of `mapSemilinear_ι`, since `simp` unfolds `ι` through `ι_apply`. -/
@[simp]
theorem mapSemilinear_mkAlgHom_ι (x : L) :
    mapSemilinear f hf (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) =
      _root_.UniversalEnvelopingAlgebra.mkAlgHom S M (TensorAlgebra.ι S (f x)) := by
  simpa using mapSemilinear_ι f hf x

@[simp]
theorem mapSemilinear_algebraMap (r : R) :
    mapSemilinear f hf (algebraMap R _ r) = algebraMap S _ (τ r) :=
  letI := restrictAlgebra M τ
  AlgHom.commutes _ r

/-- The induced homomorphism is `τ`-semilinear. -/
@[simp]
theorem mapSemilinear_smul (r : R) (u : _root_.UniversalEnvelopingAlgebra R L) :
    mapSemilinear f hf (r • u) = τ r • mapSemilinear f hf u := by
  rw [Algebra.smul_def, map_mul, mapSemilinear_algebraMap, ← Algebra.smul_def]

/-- A surjective semilinear map of Lie algebras maps the centre of the enveloping algebra into the
centre. -/
theorem mapSemilinear_mem_center (hs : Function.Surjective f)
    {z : _root_.UniversalEnvelopingAlgebra R L}
    (hz : z ∈ Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)) :
    mapSemilinear f hf z ∈ Subalgebra.center S (_root_.UniversalEnvelopingAlgebra S M) := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro b
  induction b using induction_ι S M with
  | algebraMap s => exact Algebra.commutes s _
  | ι y =>
    obtain ⟨x, rfl⟩ := hs y
    rw [← mapSemilinear_ι f hf, ← map_mul, hz, map_mul]
  | add a b ha hb => rw [add_mul, ha, hb, mul_add]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end TauCeti.UniversalEnvelopingAlgebra
