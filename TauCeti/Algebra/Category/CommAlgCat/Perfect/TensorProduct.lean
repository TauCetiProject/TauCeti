/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of perfect algebras

Let `S` be a perfect ring with `p = 0` and `E` a perfect `S`-algebra. Tensoring with `E` is an
endofunctor of perfect `S`-algebras (`TauCeti.PerfectAlgCat.tensorLeft`), with a unit
`D ⟶ E ⊗[S] D` (`TauCeti.PerfectAlgCat.tensorLeftUnit`).

## Provenance

Adapted from `New.Variety.faithfullyFlat_descent` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti.PerfectAlgCat

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [PerfectRing S p] (hp : (p : S) = 0)
  (E : PerfectAlgCat p S)

-- The body is exposed so that the algebras `((tensorLeft hp E).obj D).obj` are seen to be
-- `E.obj ⊗[S] D.obj`, on which the coefficient maps of almost descent are defined.
/-- Tensoring with a fixed perfect algebra `E`, `D ↦ E ⊗[S] D`, as an endofunctor of perfect
algebras. -/
@[expose] noncomputable def tensorLeft : PerfectAlgCat p S ⥤ PerfectAlgCat p S where
  obj D := ⟨CommAlgCat.of S (E.obj ⊗[S] D.obj), isPerfectFpAlgebra_tensorProduct hp E D⟩
  map f := ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S E.obj) f.hom.hom)⟩
  map_id _ := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- `tensorLeft hp E` maps `e ⊗ₜ d` to `e ⊗ₜ f d`. -/
@[simp]
theorem tensorLeft_map_tmul {D D' : PerfectAlgCat p S} (f : D ⟶ D') (e : E.obj) (d : D.obj) :
    ((tensorLeft hp E).map f).hom.hom (e ⊗ₜ[S] d) = e ⊗ₜ[S] f.hom.hom d :=
  rfl

/-- The unit `D ⟶ E ⊗[S] D`, `d ↦ 1 ⊗ₜ d`. -/
@[expose] noncomputable def tensorLeftUnit : 𝟭 (PerfectAlgCat p S) ⟶ tensorLeft hp E where
  app _ := ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeRight⟩
  naturality _ _ _ := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun _ ↦ rfl

/-- The unit of `tensorLeft hp E` maps `d` to `1 ⊗ₜ d`. -/
@[simp]
theorem tensorLeftUnit_app_apply (D : PerfectAlgCat p S) (d : D.obj) :
    CommAlgCat.Hom.hom (A := D.obj) ((tensorLeftUnit hp E).app D).hom d =
      (1 : E.obj) ⊗ₜ[S] d :=
  rfl

end TauCeti.PerfectAlgCat
