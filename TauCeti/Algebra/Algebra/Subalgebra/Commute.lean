/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Algebra maps with commuting images

* `AlgHom.commute_of_adjoin_eq_top`: two algebra maps have commuting images if the images of
  generating sets commute.
-/

public section

namespace AlgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Two algebra maps have commuting images if the images of generating sets commute. -/
theorem commute_of_adjoin_eq_top {f : A →ₐ[R] C} {g : B →ₐ[R] C} {s : Set A} {t : Set B}
    (hs : Algebra.adjoin R s = ⊤) (ht : Algebra.adjoin R t = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ t, Commute (f a) (g b)) (a : A) (b : B) : Commute (f a) (g b) := by
  have hb : g b ∈ Subalgebra.centralizer R (f '' s) := by
    refine Subalgebra.mem_centralizer_iff R |>.2 (Set.forall_mem_image.2 fun a ha => ?_)
    have ha' : f a ∈ Subalgebra.centralizer R (g '' t) :=
      (Subalgebra.mem_centralizer_iff R).2 (Set.forall_mem_image.2 fun b hb => (h a ha b hb).symm)
    rw [g.centralizer_image_of_adjoin_eq_top ht] at ha'
    exact ((Subalgebra.mem_centralizer_iff R).1 ha' _ ⟨b, rfl⟩).symm
  rw [f.centralizer_image_of_adjoin_eq_top hs] at hb
  exact (Subalgebra.mem_centralizer_iff R).1 hb _ ⟨a, rfl⟩

end AlgHom
