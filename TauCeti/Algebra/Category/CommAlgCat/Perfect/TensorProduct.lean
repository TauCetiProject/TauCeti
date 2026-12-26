/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Colimits
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Tensor products of perfect algebras

Let `S` be a perfect ring with `p = 0` and `E` a perfect `S`-algebra. Tensoring with `E` is an
endofunctor of perfect `S`-algebras (`TauCeti.CommAlgCat.PerfectFpAlgCat.tensorLeft`), with a unit
`D ⟶ E ⊗[S] D` (`TauCeti.CommAlgCat.PerfectFpAlgCat.tensorLeftUnit`).

## Provenance

Adapted from `New.Variety.faithfullyFlat_descent` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti.CommAlgCat.PerfectFpAlgCat

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [PerfectRing S p] (hp : (p : S) = 0)
  (E : PerfectFpAlgCat.{u} p S)

-- The body is exposed so that the algebras `((tensorLeft hp E).obj D).obj` are seen to be
-- `E.obj ⊗[S] D.obj`, on which the coefficient maps of almost descent are defined.
/-- Tensoring with a fixed perfect algebra `E`, `D ↦ E ⊗[S] D`, as an endofunctor of perfect
algebras: the restriction of `MonoidalCategory.tensorLeft E.obj` on `CommAlgCat S`. -/
@[expose] noncomputable def tensorLeft : PerfectFpAlgCat.{u} p S ⥤ PerfectFpAlgCat.{u} p S :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ MonoidalCategory.tensorLeft E.obj) fun D ↦
    isPerfectFpAlgebra_tensorProduct hp E D

/-- `tensorLeft hp E` maps `e ⊗ₜ d` to `e ⊗ₜ f d`. -/
@[simp]
theorem tensorLeft_map_tmul {D D' : PerfectFpAlgCat.{u} p S} (f : D ⟶ D') (e : E.obj) (d : D.obj) :
    ((tensorLeft hp E).map f).hom.hom (e ⊗ₜ[S] d) = e ⊗ₜ[S] f.hom.hom d :=
  rfl

/-- The unit `D ⟶ E ⊗[S] D`, `d ↦ 1 ⊗ₜ d`. -/
noncomputable def tensorLeftUnit : 𝟭 (PerfectFpAlgCat.{u} p S) ⟶ tensorLeft hp E where
  app _ := ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeRight⟩
  naturality _ _ _ := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun _ ↦ rfl

/-- The unit of `tensorLeft hp E` maps `d` to `1 ⊗ₜ d`. -/
@[simp]
theorem tensorLeftUnit_app_apply (D : PerfectFpAlgCat.{u} p S) (d : D.obj) :
    CommAlgCat.Hom.hom (A := D.obj) ((tensorLeftUnit hp E).app D).hom d =
      (1 : E.obj) ⊗ₜ[S] d :=
  (rfl)

end TauCeti.CommAlgCat.PerfectFpAlgCat
