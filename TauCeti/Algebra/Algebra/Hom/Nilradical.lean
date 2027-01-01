/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.Algebra.Algebra.Hom.Ker

/-!
# Algebra homomorphisms with nilpotent kernel

Let `B` be a reduced `R`-algebra whose structure map `R → B` is surjective, for instance a reduced
ring `R` itself. Every algebra homomorphism `A →ₐ[R] B` kills the nilpotent elements of `A`, so if
the kernel of one of them consists of nilpotent elements, it is the only one
(`AlgHom.eq_of_surjective_of_ker_le_nilradical`).
-/

public section

namespace AlgHom

/-- If the base ring surjects onto a reduced algebra `B`, an algebra homomorphism to `B` whose
kernel consists of nilpotent elements is the only algebra homomorphism to `B`. -/
theorem eq_of_surjective_of_ker_le_nilradical {R A B : Type*} [CommSemiring R] [CommRing A]
    [Semiring B] [IsReduced B] [Algebra R A] [Algebra R B]
    (hB : Function.Surjective (algebraMap R B)) {f : A →ₐ[R] B}
    (hf : RingHom.ker (f : A →+* B) ≤ nilradical A) (g : A →ₐ[R] B) : g = f :=
  ((ker_le_ker_iff_of_surjective hB).1 fun _ hx ↦
    RingHom.mem_ker.2 ((mem_nilradical.1 (hf hx)).map (g : A →+* B)).eq_zero).symm

end AlgHom
