/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.RootPairing
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Raising
import TauCeti.LinearAlgebra.RootSystem.Positive.Criteria

/-!
# The dominant root of a connected simply laced norm-two shell is the highest root

Let `B` be a positive definite integer matrix with diagonal `2` and nonpositive off-diagonal
entries whose diagram `TauCeti.diagramGraph B` is connected, such as the Cartan matrix of a
connected simply laced Dynkin diagram, and let `Φ = Matrix.normTwoShell B` be its set of roots in
simple-root coordinates. Call `θ ∈ Φ` *dominant* when `B *ᵥ θ ≥ 0`, that is, when `θ` pairs
nonnegatively with every simple root `αᵢ = Pi.single i 1`. This file proves that a dominant root
is the **highest root**: every root lies below it coordinatewise, so it is the greatest element of
`Φ`, and in particular there is at most one dominant root.

The proof runs through the root pairing of the shell, `Matrix.PosDef.normTwoShellRootPairing`,
with its base of coordinate vectors `Matrix.PosDef.normTwoShellBase`; the root pairing is
irreducible because the diagram is connected. A dominant root is positive
(`RootPairing.Base.isPos_of_forall_pairingIn_nonneg`). No simple root can be added to it, since
`θ + αᵢ ∈ Φ` would force `(B *ᵥ θ)ᵢ = -1`. So it is the highest root of the base
(`RootPairing.Base.eq_highestRoot_of_forall_root_add_notMem`), and the coordinate `j` of any root
is at most that of the highest root (`RootPairing.root'_le_root'_highestRoot`, evaluated at the
coordinate vector `Pi.single j 1`).

Connectedness is necessary: for the diagonal matrix `diag (2, 2)` of `A₁ × A₁` both simple roots
are dominant. For a valid simply laced Dynkin type, the hypotheses hold for its Cartan matrix. This
is the lemma that identifies the dominant norm-two vector given by the degrees of the irreducible
representations of a finite subgroup of `SU(2)` with the highest root of the finite Dynkin diagram
obtained by deleting the affine node of its McKay graph.

## Main results

* `Matrix.PosDef.isGreatest_normTwoShell_of_mulVec_nonneg`: **a dominant root is the highest
  root**, the greatest element of the norm-two shell. By `IsGreatest.unique` there is at most one
  dominant root.
* `TauCeti.DynkinType.isGreatest_normTwoShell_of_mulVec_nonneg`: the same for the Cartan matrix of
  a valid simply-laced Dynkin type.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §1.8, Proposition 25.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

open Matrix TauCeti

namespace Matrix.PosDef

variable {I : Type*} [Fintype I] {B : Matrix I I ℤ} {θ : I → ℤ}

/-- **A dominant root is the highest root.** For a positive definite Gram matrix with diagonal
`2`, nonpositive off-diagonal entries and preconnected diagram, such as the Cartan matrix of a
connected simply laced Dynkin diagram, a vector `θ` of the norm-two shell pairing nonnegatively
with every coordinate vector is the greatest element of the shell: every root lies below `θ`
coordinatewise. -/
theorem isGreatest_normTwoShell_of_mulVec_nonneg (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hconn : (diagramGraph B).Preconnected)
    (hθ : θ ∈ B.normTwoShell) (hdom : 0 ≤ B *ᵥ θ) : IsGreatest B.normTwoShell θ := by
  classical
  have : Nonempty I := not_isEmpty_iff.mp fun _ ↦
    ne_zero_of_mem_normTwoShell hθ (Subsingleton.elim _ _)
  have := hB.finite_normTwoShell.to_subtype
  have : Nonempty B.normTwoShell := ⟨⟨θ, hθ⟩⟩
  have := hB.isIrreducible_normTwoShellRootPairing ℚ hdiag ⟨hconn⟩
  set b := hB.normTwoShellBase ℚ hdiag hoff
  have hsupp {k} (hk : k ∈ b.support) : ∃ i, k = normTwoShellSimple hdiag i := by
    obtain ⟨i, rfl⟩ : ∃ i, normTwoShellSimple hdiag i = k := by simpa [b] using hk
    exact ⟨i, rfl⟩
  -- The pairing of a root `c` with the simple coroot `αᵢ` is `(B *ᵥ c) i`.
  have hpair (c : I → ℤ) (i : I) : c ⬝ᵥ B *ᵥ Pi.single i 1 = (B *ᵥ c) i := by
    rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm, single_one_dotProduct]
  have hpos : b.IsPos ⟨θ, hθ⟩ := b.isPos_of_forall_pairingIn_nonneg fun k hk ↦ by
    obtain ⟨i, rfl⟩ := hsupp hk
    rw [pairingIn_normTwoShellRootPairing, coe_normTwoShellSimple, hpair]
    exact hdom i
  -- No simple root can be added to `θ`, since `θ + αᵢ ∈ Φ` would force `(B *ᵥ θ) i = -1`.
  have htop : (⟨θ, hθ⟩ : B.normTwoShell) = b.highestRoot :=
    b.eq_highestRoot_of_forall_root_add_notMem hpos fun k hk ⟨m, hm⟩ ↦ by
      obtain ⟨i, rfl⟩ := hsupp hk
      have hm' : m.val = θ + Pi.single i 1 := funext fun j ↦ by
        have h := congrFun hm j
        simp only [root_normTwoShellRootPairing, coe_normTwoShellSimple, Pi.add_apply,
          Pi.single_apply] at h ⊢
        split_ifs at h ⊢ <;> exact_mod_cast h
      have h := (hB.isHermitian.isSymm.add_mem_normTwoShell_iff hθ
        (single_mem_normTwoShell (hdiag i))).mp (hm' ▸ m.property)
      rw [hpair] at h
      have := hdom i
      simp only [Pi.zero_apply] at this
      omega
  refine ⟨hθ, fun a ha j ↦ ?_⟩
  have h := RootPairing.root'_le_root'_highestRoot (b := b) (x := Pi.single j 1)
    (fun k hk ↦ ?_) ⟨a, ha⟩
  · rw [← htop] at h
    simpa [RootPairing.root'] using h
  · obtain ⟨i, rfl⟩ := hsupp hk
    rcases eq_or_ne j i with rfl | hji
    · simp [RootPairing.root']
    · simp [RootPairing.root', Pi.single_apply, hji]

end Matrix.PosDef

namespace TauCeti

/-- **A dominant root of a simply-laced Dynkin type is its highest root**: for a valid simply-laced
Dynkin type, a vector of the norm-two shell of its Cartan matrix pairing nonnegatively with every
simple root is the greatest element of the shell. -/
theorem DynkinType.isGreatest_normTwoShell_of_mulVec_nonneg {s : DynkinType} (hs : s.Valid)
    (hsl : s.IsSimplyLaced) {θ : Fin s.rank → ℤ} (hθ : θ ∈ s.cartanMatrix.normTwoShell)
    (hdom : 0 ≤ s.cartanMatrix *ᵥ θ) : IsGreatest s.cartanMatrix.normTwoShell θ :=
  Matrix.PosDef.isGreatest_normTwoShell_of_mulVec_nonneg
    (Matrix.posDef_map_intCast_iff.mp hsl.posDef_map_intCast_cartanMatrix)
    s.cartanMatrix_apply_same (fun _ _ h ↦ s.cartanMatrix_apply_le_zero_of_ne h)
    (connected_diagramGraph_cartanMatrix hs).preconnected hθ hdom

end TauCeti
