/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.HyperplanePreserving
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.LinearIndependent.Sequence
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Projectivization.FundamentalTheorem
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.LinearAlgebra.SesquilinearForm.Reflexive
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The Kakutani–Mackey Hilbertization theorems

Let `B` be a Banach space over `ℝ` or `ℂ`, and suppose `perp` is an order-reversing involution on
the lattice `ClosedSubmodule 𝕜 B` of closed subspaces of `B` with trivial intersections
`X ∩ perp X = {0}`. This file proves that `perp` is the orthogonal complement of a complete
inner-product structure on `B` whose norm is equivalent to the given one:

* `TauCeti.kakutaniMackey_complex`: the complex theorem, for any infinite-dimensional complex
  Banach space `B`.
* `TauCeti.kakutaniMackey_real`: the real theorem, for any real Banach space `B` with
  `3 ≤ Module.rank ℝ B` (finite- or infinite-dimensional).
* `TauCeti.exists_orthocomplementation_not_inner_fin_two`: sharpness of the rank hypothesis in
  the real case — `ℝ²` carries an order-reversing involution with trivial intersections that is
  not induced by any inner product.

The proof also exports the reusable polarity image formula:

* `TauCeti.image_eq_orthogonalBilin_perp`: over a complete nontrivially normed field `𝕜`, if a
  surjective map `S : B → B*` satisfies `S x y = 0 ↔ y ∈ perp (𝕜 ∙ x)`, then `S '' X = (perp X)⁰`
  for every closed subspace `X`.

The equivalent-norm estimates and coercivity constructor for positive Hermitian dual maps live in
`TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace` under `ContinuousLinearMap`.

## Proof outline

The map sending a line `𝕜 ∙ x` to the line `((𝕜 ∙ x)⊥)⁰` in the continuous dual `B*` is a
line-preserving bijection `ℙ 𝕜 B ≃ ℙ 𝕜 B*`. By the fundamental theorem of projective geometry
(`Projectivization.PreservesLines.exists_map_eq`), it is induced by a bijective `σ`-semilinear
map `S : B →ₛₗ[σ] B*` satisfying `S x y = 0 ↔ y ∈ perp (𝕜 ∙ x)`. By
`TauCeti.image_eq_orthogonalBilin_perp`, `S` maps every closed hyperplane onto a closed
hyperplane, so the automatic-continuity lemmas in
`TauCeti.Analysis.Normed.Operator.HyperplanePreserving` show that `S` and `S⁻¹` are bounded, with
`σ = id` over `ℝ` and `σ ∈ {id, conj}` over `ℂ`. The polarity makes `(x, y) ↦ S x y` reflexive
and anisotropic. Over `ℂ`, `σ = id` is ruled out because any complex bilinear form on a
two-dimensional subspace has a nonzero isotropic vector. The Birkhoff–von Neumann reflexive-form
lemmas (`TauCeti.LinearAlgebra.SesquilinearForm.Reflexive`) rescale `S` to be Hermitian,
`QuadraticForm.anisotropic_iff_posDef_or_negDef` makes its real diagonal have constant sign, and
`ContinuousLinearMap.coerciveHermitianFormOfBound` produces the desired Hilbert space as the
energy space of `±S`.

## References

* S. Kakutani, G. W. Mackey, *Two characterizations of real Hilbert space*, Ann. of Math. 45
  (1944), 50–58 (Theorems 1 and 2).
* S. Kakutani, G. W. Mackey, *Ring and lattice characterizations of complex Hilbert space*,
  Bull. Amer. Math. Soc. 52 (1946), 727–733.
* M. Pankov, *Wigner-type theorems for Hilbert Grassmannians*, London Mathematical Society
  Lecture Note Series 460, Cambridge University Press, 2020 (Theorem 3.16).
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

universe u

namespace TauCeti

/-! ### Polarity, collineation, and the image formula -/

section PolarityImage

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [Module 𝕜 B]
  [ContinuousSMul 𝕜 B] [T2Space B]

variable (𝕜) in
private def closedLine (x : B) : ClosedSubmodule 𝕜 B :=
  ⟨𝕜 ∙ x, Submodule.isClosed_of_finiteDimensional _⟩

private lemma toSubmodule_closedLine (x : B) : (closedLine 𝕜 x).toSubmodule = 𝕜 ∙ x := rfl

private lemma mem_closedLine_iff {x y : B} : y ∈ closedLine 𝕜 x ↔ y ∈ 𝕜 ∙ x := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, toSubmodule_closedLine]

private lemma self_mem_closedLine (x : B) : x ∈ closedLine 𝕜 x :=
  mem_closedLine_iff.mpr (Submodule.mem_span_singleton_self x)

private lemma closedLine_le_iff {x : B} {X : ClosedSubmodule 𝕜 B} :
    closedLine 𝕜 x ≤ X ↔ x ∈ X := by
  rw [← ClosedSubmodule.toSubmodule_le_toSubmodule, toSubmodule_closedLine,
    Submodule.span_singleton_le_iff_mem, ClosedSubmodule.mem_toSubmodule_iff]

private lemma closedLine_eq_of_mem_of_ne_zero {x y : B} (hy : y ∈ closedLine 𝕜 x) (hy0 : y ≠ 0) :
    closedLine 𝕜 y = closedLine 𝕜 x :=
  ClosedSubmodule.toSubmodule_injective <| by
    rw [toSubmodule_closedLine, toSubmodule_closedLine]
    exact Submodule.span_singleton_eq_of_mem_of_ne_zero (mem_closedLine_iff.mp hy) hy0

/-- **Polarity image formula.** If `perp` is an order-reversing involution on the closed subspaces
of `B` and `S : B → B*` is a surjective map satisfying `S x y = 0 ↔ y ∈ perp (𝕜 ∙ x)`, then `S`
maps every closed subspace `X` onto the continuous annihilator `(perp X)⁰`. -/
theorem image_eq_orthogonalBilin_perp {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    {S : B → StrongDual 𝕜 B} (hSsurj : Function.Surjective S)
    (hSker : ∀ x y, S x y = 0 ↔ y ∈ perp ⟨𝕜 ∙ x, Submodule.isClosed_of_finiteDimensional _⟩)
    (X : ClosedSubmodule 𝕜 B) :
    S '' (X : Set B) =
      ((perp X).toSubmodule.orthogonalBilin (topDualPairing 𝕜 B).flip : Set (StrongDual 𝕜 B)) := by
  ext f
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Submodule.mem_orthogonalBilin.mpr fun y hy ↦ ?_
    rw [LinearMap.flip_apply, topDualPairing_apply]
    exact (hSker x y).mpr (hanti (closedLine 𝕜 x) X (closedLine_le_iff.mpr hx) hy)
  · intro hf
    obtain ⟨x, rfl⟩ := hSsurj f
    have hle : perp X ≤ perp (closedLine 𝕜 x) := fun y hy ↦
      (hSker x y).mp <| by
        simpa [LinearMap.flip_apply, topDualPairing_apply] using
          Submodule.mem_orthogonalBilin.mp hf y hy
    have hle' : closedLine 𝕜 x ≤ X := by
      rw [← hinv (closedLine 𝕜 x), ← hinv X]
      exact hanti _ _ hle
    exact ⟨x, closedLine_le_iff.mp hle', rfl⟩

end PolarityImage

section Polarity

variable {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

variable (𝕜) in
private def closedPair (x y : B) : ClosedSubmodule 𝕜 B :=
  ⟨Submodule.span 𝕜 {x, y}, by
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({x, y} : Set B)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    exact Submodule.isClosed_of_finiteDimensional _⟩

variable (𝕜) in
private def closedKer (f : StrongDual 𝕜 B) : ClosedSubmodule 𝕜 B :=
  (⊥ : ClosedSubmodule 𝕜 𝕜).comap f

private lemma mem_closedKer_iff {f : StrongDual 𝕜 B} {x : B} : x ∈ closedKer 𝕜 f ↔ f x = 0 := by
  simp [closedKer]

private lemma toSubmodule_closedPair (x y : B) :
    (closedPair 𝕜 x y).toSubmodule = Submodule.span 𝕜 {x, y} := rfl

private lemma toSubmodule_closedKer (f : StrongDual 𝕜 B) :
    (closedKer 𝕜 f).toSubmodule = LinearMap.ker f.toLinearMap := by
  ext x
  simp [closedKer, LinearMap.mem_ker]

private lemma closedLine_rep_mk {x : B} (hx : x ≠ 0) :
    closedLine 𝕜 (Projectivization.mk 𝕜 x hx).rep = closedLine 𝕜 x :=
  ClosedSubmodule.toSubmodule_injective <| by
    rw [toSubmodule_closedLine, toSubmodule_closedLine, ← Projectivization.submodule_eq,
      Projectivization.submodule_mk]

private lemma orthogonalBilin_span_singleton_topDualPairing (f : StrongDual 𝕜 B) :
    (𝕜 ∙ f).orthogonalBilin (topDualPairing 𝕜 B) = (closedKer 𝕜 f).toSubmodule := by
  rw [Submodule.orthogonalBilin_span_singleton, toSubmodule_closedKer]
  simp only [topDualPairing, ContinuousLinearMap.coeLM_apply]

private lemma closedPair_eq_sup (x y : B) : closedPair 𝕜 x y = closedLine 𝕜 x ⊔ closedLine 𝕜 y := by
  apply ClosedSubmodule.toSubmodule_injective
  rw [ClosedSubmodule.toSubmodule_sup, toSubmodule_closedLine, toSubmodule_closedLine,
    ← Submodule.span_insert, ← toSubmodule_closedPair]
  exact congrArg ClosedSubmodule.toSubmodule
    (Submodule.closure_eq' (closedPair 𝕜 x y).isClosed').symm

private def perpOrderIso {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X) :
    ClosedSubmodule 𝕜 B ≃o (ClosedSubmodule 𝕜 B)ᵒᵈ where
  toFun X := OrderDual.toDual (perp X)
  invFun X := perp (OrderDual.ofDual X)
  left_inv := hinv
  right_inv X := by dsimp only; rw [hinv, OrderDual.toDual_ofDual]
  map_rel_iff' {X Y} := by
    change OrderDual.toDual (perp X) ≤ OrderDual.toDual (perp Y) ↔ X ≤ Y
    rw [OrderDual.toDual_le_toDual]
    exact ⟨fun h ↦ by simpa [hinv] using hanti (perp Y) (perp X) h, hanti X Y⟩

variable {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}

private lemma perpOrderIso_apply (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (X : ClosedSubmodule 𝕜 B) :
    perpOrderIso hanti hinv X = OrderDual.toDual (perp X) := rfl

private lemma perpOrderIso_symm_apply (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (X : (ClosedSubmodule 𝕜 B)ᵒᵈ) :
    (perpOrderIso hanti hinv).symm X = perp (OrderDual.ofDual X) := rfl

private lemma le_perp_iff (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) {X Y : ClosedSubmodule 𝕜 B} :
    X ≤ perp Y ↔ Y ≤ perp X := by
  simpa only [perpOrderIso_apply, perpOrderIso_symm_apply, OrderDual.ofDual_toDual,
    OrderDual.toDual_le_toDual] using
    (perpOrderIso hanti hinv).le_symm_apply (x := X) (y := OrderDual.toDual Y)

private lemma perp_bot (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) : perp ⊥ = ⊤ := by
  have h := congrArg OrderDual.ofDual (perpOrderIso hanti hinv).map_bot
  simpa only [perpOrderIso_apply, OrderDual.ofDual_toDual, OrderDual.ofDual_bot] using h

private lemma perp_closedPair (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (x y : B) :
    perp (closedPair 𝕜 x y) = perp (closedLine 𝕜 x) ⊓ perp (closedLine 𝕜 y) := by
  rw [closedPair_eq_sup]
  have h := congrArg OrderDual.ofDual
    ((perpOrderIso hanti hinv).map_sup (closedLine 𝕜 x) (closedLine 𝕜 y))
  simpa only [perpOrderIso_apply, OrderDual.ofDual_toDual, ofDual_sup] using h

private lemma exists_ne_zero_perp_closedKer (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    {f : StrongDual 𝕜 B} (hf : f ≠ 0) :
    ∃ x : B, x ≠ 0 ∧ perp (closedKer 𝕜 f) = closedLine 𝕜 x := by
  have hne : (perp (closedKer 𝕜 f)).toSubmodule ≠ ⊥ := fun h ↦ hf <| by
    have htop : closedKer 𝕜 f = ⊤ := by
      rw [← hinv (closedKer 𝕜 f), ClosedSubmodule.toSubmodule_eq_bot.mp h, perp_bot hanti hinv]
    ext y
    exact mem_closedKer_iff.mp (htop.symm ▸ ClosedSubmodule.mem_top)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfx : f.toLinearMap x ≠ 0 :=
    fun h0 ↦ hx0 (hdisj (closedKer 𝕜 f) x (mem_closedKer_iff.mpr h0) hx)
  have hsup := LinearMap.span_singleton_sup_ker_eq_top f.toLinearMap hfx
  have hdisj' : Disjoint (LinearMap.ker f.toLinearMap) (perp (closedKer 𝕜 f)).toSubmodule :=
    Submodule.disjoint_def.mpr fun v hv hvp ↦
      hdisj (closedKer 𝕜 f) v (mem_closedKer_iff.mpr (LinearMap.mem_ker.mp hv)) hvp
  have heq : (𝕜 ∙ x) = (perp (closedKer 𝕜 f)).toSubmodule :=
    (le_iff_eq_of_codisjoint_of_disjoint (codisjoint_iff.mpr hsup) hdisj').mp
      ((Submodule.span_singleton_le_iff_mem x _).mpr hx)
  exact ⟨x, hx0, ClosedSubmodule.toSubmodule_injective <| by
    rw [toSubmodule_closedLine]
    exact heq.symm⟩

private lemma exists_dual_ker_eq_perp_line (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    {x : B} (hx0 : x ≠ 0) :
    ∃ f : StrongDual 𝕜 B, f ≠ 0 ∧ perp (closedLine 𝕜 x) = closedKer 𝕜 f := by
  have hxnot : x ∉ (perp (closedLine 𝕜 x)).toSubmodule := fun hx ↦
    hx0 (hdisj (closedLine 𝕜 x) x (self_mem_closedLine x)
      ((ClosedSubmodule.mem_toSubmodule_iff x _).mp hx))
  obtain ⟨f, hfv, hfx⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one
    (perp (closedLine 𝕜 x)).isClosed hxnot
  have hf : f ≠ 0 := fun h ↦ by simp [h] at hfx
  have hle : perp (closedLine 𝕜 x) ≤ closedKer 𝕜 f :=
    fun y hy ↦ mem_closedKer_iff.mpr (hfv y hy)
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_perp_closedKer hanti hinv hdisj hf
  have hzx : closedLine 𝕜 z = closedLine 𝕜 x := by
    refine closedLine_eq_of_mem_of_ne_zero ?_ hz0
    rw [← hinv (closedLine 𝕜 x)]
    exact (hz ▸ hanti _ _ hle) (self_mem_closedLine z)
  exact ⟨f, hf, by rw [← hzx, ← hz, hinv]⟩

private noncomputable def polarityMap (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    (x : ℙ 𝕜 B) : ℙ 𝕜 (StrongDual 𝕜 B) :=
  let h := exists_dual_ker_eq_perp_line hanti hinv hdisj x.rep_ne_zero
  Projectivization.mk 𝕜 h.choose h.choose_spec.1

private lemma polarityMap_ker (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    (x : ℙ 𝕜 B) :
    (perp (closedLine 𝕜 x.rep)).toSubmodule =
      (polarityMap hanti hinv hdisj x).submodule.orthogonalBilin (topDualPairing 𝕜 B) := by
  let h := exists_dual_ker_eq_perp_line hanti hinv hdisj x.rep_ne_zero
  rw [polarityMap, Projectivization.submodule_mk, orthogonalBilin_span_singleton_topDualPairing]
  exact congrArg ClosedSubmodule.toSubmodule h.choose_spec.2

private lemma polarityMap_surjective (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    Function.Surjective (polarityMap hanti hinv hdisj) := fun q ↦ by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_perp_closedKer hanti hinv hdisj q.rep_ne_zero
  let p : ℙ 𝕜 B := Projectivization.mk 𝕜 x hx0
  have hker : (polarityMap hanti hinv hdisj p).submodule.orthogonalBilin (topDualPairing 𝕜 B) =
      q.submodule.orthogonalBilin (topDualPairing 𝕜 B) := by
    rw [← polarityMap_ker hanti hinv hdisj p, closedLine_rep_mk hx0, ← hx, hinv,
      Projectivization.submodule_eq, orthogonalBilin_span_singleton_topDualPairing]
  refine ⟨p, Projectivization.submodule_injective ?_⟩
  rw [← Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional
      (polarityMap hanti hinv hdisj p).submodule,
    ← Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional
      q.submodule, hker]

private lemma polarityMap_preservesLines (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    Projectivization.PreservesLines (polarityMap hanti hinv hdisj) := by
  rw [Projectivization.preservesLines_iff]
  intro x y z
  let κ := polarityMap hanti hinv hdisj
  let P := topDualPairing 𝕜 B
  let W : Submodule 𝕜 (StrongDual 𝕜 B) := (κ x).submodule ⊔ (κ y).submodule
  have hW_orth : W.orthogonalBilin P = (perp (closedPair 𝕜 x.rep y.rep)).toSubmodule := by
    rw [perp_closedPair hanti hinv, ClosedSubmodule.toSubmodule_inf,
      polarityMap_ker hanti hinv hdisj x, polarityMap_ker hanti hinv hdisj y,
      Submodule.orthogonalBilin_sup]
  have hW_fd : FiniteDimensional 𝕜 W :=
    inferInstanceAs (FiniteDimensional 𝕜 ↥((κ x).submodule ⊔ (κ y).submodule))
  have hW_bip :=
    Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional W
  calc z.submodule ≤ x.submodule ⊔ y.submodule
      ↔ z.rep ∈ Submodule.span 𝕜 {x.rep, y.rep} :=
        (Projectivization.rep_mem_span_pair_iff_submodule_le x y z).symm
    _ ↔ closedLine 𝕜 z.rep ≤ closedPair 𝕜 x.rep y.rep := by
        rw [closedLine_le_iff, ← ClosedSubmodule.mem_toSubmodule_iff, toSubmodule_closedPair]
    _ ↔ perp (closedPair 𝕜 x.rep y.rep) ≤ perp (closedLine 𝕜 z.rep) := by
        simpa only [perpOrderIso_apply, OrderDual.toDual_le_toDual] using
          ((perpOrderIso hanti hinv).map_rel_iff
            (a := closedLine 𝕜 z.rep) (b := closedPair 𝕜 x.rep y.rep)).symm
    _ ↔ W.orthogonalBilin P ≤ (κ z).submodule.orthogonalBilin P := by
        rw [← ClosedSubmodule.toSubmodule_le_toSubmodule, hW_orth,
          polarityMap_ker hanti hinv hdisj z]
    _ ↔ (κ z).submodule ≤ (W.orthogonalBilin P).orthogonalBilin P.flip :=
        (Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin (B := P)).symm
    _ ↔ (κ z).submodule ≤ W := by rw [hW_bip]

private lemma polarity_hyperplane (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    {σ : 𝕜 →+* 𝕜} {S : B →ₛₗ[σ] StrongDual 𝕜 B} (hSsurj : Function.Surjective S)
    (hSker : ∀ x y, S x y = 0 ↔ y ∈ perp (closedLine 𝕜 x)) (f : StrongDual 𝕜 B) (hf : f ≠ 0) :
    ∃ g : StrongDual 𝕜 (StrongDual 𝕜 B), S '' f.ker = g.ker := by
  obtain ⟨u, _, hu⟩ := exists_ne_zero_perp_closedKer hanti hinv hdisj hf
  refine ⟨ContinuousLinearMap.apply 𝕜 𝕜 u, ?_⟩
  have himg := image_eq_orthogonalBilin_perp hanti hinv hSsurj hSker (closedKer 𝕜 f)
  rw [hu, ← ClosedSubmodule.coe_toSubmodule, toSubmodule_closedKer] at himg
  rw [himg]
  ext ψ
  simp only [SetLike.mem_coe, toSubmodule_closedLine, Submodule.orthogonalBilin_span_singleton,
    LinearMap.mem_ker, LinearMap.flip_apply, topDualPairing_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply]

private lemma exists_polarity_semilinearEquiv (hrank : 3 ≤ Module.rank 𝕜 B)
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    ∃ (σ : 𝕜 ≃+* 𝕜) (S : B →ₛₗ[(σ : 𝕜 →+* 𝕜)] StrongDual 𝕜 B),
      Function.Bijective S ∧
      (∀ x y, S x y = 0 ↔ y ∈ perp (closedLine 𝕜 x)) ∧
      (∀ x y, S x y = 0 → S y x = 0) ∧
      (∀ x, S x x = 0 ↔ x = 0) ∧
      (∀ f : StrongDual 𝕜 B, f ≠ 0 →
        ∃ g : StrongDual 𝕜 (StrongDual 𝕜 B), S '' f.ker = g.ker) := by
  let κ := polarityMap hanti hinv hdisj
  obtain ⟨σ, S, hSbij, hmap⟩ := (polarityMap_preservesLines hanti hinv hdisj).exists_map_eq
    (polarityMap_surjective hanti hinv hdisj) hrank
  have hSker (x y : B) : S x y = 0 ↔ y ∈ perp (closedLine 𝕜 x) := by
    by_cases hx : x = 0
    · subst hx
      have hbot : closedLine 𝕜 (0 : B) = ⊥ :=
        ClosedSubmodule.toSubmodule_injective <| by
          rw [toSubmodule_closedLine, ClosedSubmodule.toSubmodule_bot,
            Submodule.span_singleton_eq_bot]
      rw [hbot, perp_bot hanti hinv]; simp
    let p : ℙ 𝕜 B := Projectivization.mk 𝕜 x hx
    have hsub : 𝕜 ∙ S x = (κ p).submodule := by
      have h1 := congrArg Projectivization.submodule (congrFun hmap p)
      dsimp only [p] at h1
      rwa [Projectivization.map_mk, Projectivization.submodule_mk] at h1
    have hpx : closedLine 𝕜 p.rep = closedLine 𝕜 x := closedLine_rep_mk hx
    rw [← ClosedSubmodule.mem_toSubmodule_iff, ← hpx, polarityMap_ker hanti hinv hdisj p, ← hsub,
      Submodule.orthogonalBilin_span_singleton, LinearMap.mem_ker, topDualPairing_apply]
  have hrefl (x y : B) : S x y = 0 → S y x = 0 := fun h ↦ by
    rw [hSker] at h ⊢
    exact closedLine_le_iff.mp ((le_perp_iff hanti hinv).mp (closedLine_le_iff.mpr h))
  have hdef (x : B) : S x x = 0 ↔ x = 0 :=
    ⟨fun h ↦ hdisj (closedLine 𝕜 x) x (self_mem_closedLine x) ((hSker x x).mp h),
      fun h ↦ by simp [h]⟩
  exact ⟨σ, S, hSbij, hSker, hrefl, hdef,
    polarity_hyperplane hanti hinv hdisj hSbij.surjective hSker⟩

end Polarity

/-! ### Shared finish from a Hermitian dual map bounded below -/

private lemma exists_hilbert_of_hermitian_bound {𝕜 : Type*} {B : Type u} [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
    [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (S : B →L⋆[𝕜] StrongDual 𝕜 B) {K : ℝ} (hbound : ∀ x, ‖x‖ ≤ K * ‖S x‖)
    (hS : ∀ x y, S x y = star (S y x)) (hdef : ∀ x, x ≠ 0 → S x x ≠ 0)
    (hker : ∀ u v, S u v = 0 ↔ v ∈ perp (closedLine 𝕜 u)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
      (e : B ≃L[𝕜] H), ∀ (X : ClosedSubmodule 𝕜 B) (v : B),
        v ∈ perp X ↔ ∀ u ∈ X, inner 𝕜 (e u) (e v) = 0 := by
  have finish (S₀ : B →L⋆[𝕜] StrongDual 𝕜 B) (hbound₀ : ∀ x, ‖x‖ ≤ K * ‖S₀ x‖)
      (hS₀ : ∀ x y, S₀ x y = star (S₀ y x)) (hpos : ∀ x, 0 ≤ RCLike.re (S₀ x x))
      (hker₀ : ∀ u v, S₀ u v = 0 ↔ v ∈ perp (closedLine 𝕜 u)) :
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
        (e : B ≃L[𝕜] H), ∀ (X : ClosedSubmodule 𝕜 B) (v : B),
          v ∈ perp X ↔ ∀ u ∈ X, inner 𝕜 (e u) (e v) = 0 := by
    let a := S₀.coerciveHermitianFormOfBound hS₀ hpos hbound₀
    refine ⟨a.EnergySpace, inferInstance, inferInstance, inferInstance, a.toEnergySpace,
      fun X v ↦ ?_⟩
    have hmem : v ∈ perp X ↔ ∀ u ∈ X, u ∈ perp (closedLine 𝕜 v) :=
      ⟨fun hv u hu ↦ (le_perp_iff hanti hinv).mp (closedLine_le_iff.mpr hv) hu,
        fun h ↦ closedLine_le_iff.mp ((le_perp_iff hanti hinv).mpr fun u hu ↦ h u hu)⟩
    rw [hmem]
    refine forall₂_congr fun u _ ↦ ?_
    rw [a.inner_toEnergySpace, ContinuousLinearMap.coerciveHermitianFormOfBound_form,
      ← hker₀ v u, hS₀ v u, star_eq_zero]
  let Q : QuadraticForm ℝ B := LinearMap.BilinMap.toQuadraticMap S.reBilin.toLinearMap₁₂
  have hQ_apply (x : B) : Q x = RCLike.re (S x x) := by
    simp [Q, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  have hQ : Q.Anisotropic := fun x hx ↦ by
    by_contra hx0
    have hreal : (RCLike.re (S x x) : 𝕜) = S x x := by
      simpa [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
        S.toLinearMap₁₂.ofReal_re_apply_self_of_eq_star hS x
    exact hdef x hx0 (by rw [← hreal, ← hQ_apply x, hx]; simp)
  rcases (QuadraticForm.anisotropic_iff_posDef_or_negDef Q).mp hQ with hpos | hneg
  · exact finish S hbound hS (fun x ↦ hQ_apply x ▸ hpos.nonneg x) hker
  · exact finish (-S)
      (fun x ↦ by simpa only [FunLike.coe_neg, Pi.neg_apply, norm_neg] using hbound x)
      (fun x y ↦ by simp only [FunLike.coe_neg, Pi.neg_apply, hS x y, star_neg])
      (fun x ↦ by
        have := hneg.nonneg x
        simp only [neg_apply, hQ_apply, neg_nonneg] at this
        simpa [FunLike.coe_neg, Pi.neg_apply] using this)
      (fun u v ↦ by simp only [FunLike.coe_neg, Pi.neg_apply, neg_eq_zero, hker u v])

/-! ### The complex Kakutani–Mackey theorem -/

private lemma not_ringHom_id_of_anisotropic {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {σ : ℂ ≃+* ℂ} {S : B →ₛₗ[(σ : ℂ →+* ℂ)] StrongDual ℂ B}
    (hσid : (σ : ℂ →+* ℂ) = RingHom.id ℂ) (hdef : ∀ x, S x x = 0 ↔ x = 0)
    (hrank : 2 ≤ Module.rank ℂ B) : False := by
  let h₀ : B →ₗ[ℂ] StrongDual ℂ B :=
    { toFun := S, map_add' := S.map_add', map_smul' := fun c x ↦ by simp [hσid] }
  let h : B →ₗ[ℂ] B →ₗ[ℂ] ℂ := (ContinuousLinearMap.coeLM ℂ).comp h₀
  have hh_apply (x y : B) : h x y = S x y := by
    simp [h, h₀, ContinuousLinearMap.coeLM_apply]
  have hQ₀ : (LinearMap.BilinMap.toQuadraticMap h).Anisotropic := fun x hx ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hh_apply] at hx
    exact (hdef x).mp hx
  exact QuadraticForm.not_anisotropic_of_two_le_rank_of_isAlgClosed
    (LinearMap.BilinMap.toQuadraticMap h) hrank hQ₀

private lemma exists_hermitian_of_conjEquiv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {perp : ClosedSubmodule ℂ B → ClosedSubmodule ℂ B}
    (E' : B ≃ₗ⋆[ℂ] StrongDual ℂ B) (hcont : Continuous E') (hcont_symm : Continuous E'.symm)
    (hker : ∀ x y, E' x y = 0 ↔ y ∈ perp (closedLine ℂ x))
    (hrefl : ∀ x y, E' x y = 0 → E' y x = 0) (hdef : ∀ x, E' x x = 0 ↔ x = 0) :
    ∃ (S₁ : B →L⋆[ℂ] StrongDual ℂ B) (K : ℝ),
      (∀ x, ‖x‖ ≤ K * ‖S₁ x‖) ∧ (∀ x y, S₁ x y = star (S₁ y x)) ∧
      (∀ x, x ≠ 0 → S₁ x x ≠ 0) ∧ (∀ x y, S₁ x y = 0 ↔ y ∈ perp (closedLine ℂ x)) := by
  let h' : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ := (ContinuousLinearMap.coeLM ℂ).comp E'.toLinearMap
  have hh'_apply (x y : B) : h' x y = E' x y := by
    simp [h', ContinuousLinearMap.coeLM_apply]
  have hh'_refl : h'.IsRefl := fun x y hxy ↦ by
    rw [hh'_apply] at hxy ⊢
    exact hrefl x y hxy
  have hconj_ne : starRingEnd ℂ ≠ RingHom.id ℂ := fun h ↦ by
    have := RingHom.congr_fun h Complex.I
    simp only [Complex.conj_I, RingHom.id_apply] at this
    exact Complex.I_ne_zero (by linear_combination -this / 2)
  obtain ⟨α, hα0, hαsymm⟩ := LinearMap.IsRefl.exists_smul_isSymm starRingEnd_self_apply
    hconj_ne hh'_refl
  let e : B ≃L⋆[ℂ] StrongDual ℂ B :=
    (ContinuousLinearEquiv.mk E' hcont hcont_symm).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 α hα0))
  have he_apply (x y : B) : (e : B →L⋆[ℂ] StrongDual ℂ B) x y = α * E' x y := by
    simp [e, Units.smul_def, smul_eq_mul]
  have hanti_e : AntilipschitzWith ‖(e.symm : StrongDual ℂ B →L⋆[ℂ] B)‖₊
      (e : B →L⋆[ℂ] StrongDual ℂ B) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using e.antilipschitzWith
  refine ⟨(e : B →L⋆[ℂ] StrongDual ℂ B), _,
    fun x ↦ ContinuousLinearMap.bound_of_antilipschitz (e : B →L⋆[ℂ] StrongDual ℂ B) hanti_e x,
    fun x y ↦ by
      have := (LinearMap.isSymm_iff_eq_star (a := α • h')).mp hαsymm x y
      simpa only [he_apply, LinearMap.smul_apply, smul_eq_mul, hh'_apply,
        starRingEnd_apply, star_mul'] using this,
    fun x hx ↦ by
      rw [he_apply]
      exact mul_ne_zero hα0 (mt (hdef x).mp hx),
    fun x y ↦ by
      rw [he_apply, mul_eq_zero, or_iff_right hα0]
      exact hker x y⟩

/-- **The complex Kakutani–Mackey theorem.** An order-reversing involution of the closed-subspace
lattice of an infinite-dimensional complex Banach space with trivial intersections is the
orthogonal complement of a complete complex inner-product structure transported along a continuous
linear equivalence. -/
theorem kakutaniMackey_complex {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (hB : ¬ FiniteDimensional ℂ B)
    (perp : ClosedSubmodule ℂ B → ClosedSubmodule ℂ B)
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : B ≃L[ℂ] H), ∀ (X : ClosedSubmodule ℂ B) (v : B),
        v ∈ perp X ↔ ∀ u ∈ X, inner ℂ (e u) (e v) = 0 := by
  obtain ⟨v₀, hv₀⟩ := Module.exists_linearIndependent_nat_of_not_finite hB
  have hrank : 3 ≤ Module.rank ℂ B :=
    (by norm_num : (3 : Cardinal) ≤ Cardinal.aleph0).trans hv₀.aleph0_le_rank
  obtain ⟨σ, S, hSbij, hker, hrefl, hdef, hhyp⟩ :=
    exists_polarity_semilinearEquiv hrank hanti hinv hdisj
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  let E : B ≃ₛₗ[(σ : ℂ →+* ℂ)] StrongDual ℂ B := LinearEquiv.ofBijective S hSbij
  have hE_apply (x : B) : E x = S x := LinearEquiv.ofBijective_apply S x
  obtain ⟨hσ, hcont, hcont_symm⟩ :=
    E.ringHom_eq_id_or_conj_and_continuous_and_continuous_symm hB
      (by simpa only [funext hE_apply] using hhyp)
  have hσ_conj : (σ : ℂ →+* ℂ) = starRingEnd ℂ :=
    hσ.resolve_left fun hσid ↦
      not_ringHom_id_of_anisotropic hσid hdef ((by norm_num : (2 : Cardinal) ≤ 3).trans hrank)
  let E' : B ≃ₗ⋆[ℂ] StrongDual ℂ B :=
    { toFun := E, invFun := E.symm, left_inv := E.left_inv, right_inv := E.right_inv,
      map_add' := E.map_add',
      map_smul' c x := by
        ext z
        simpa [hσ_conj] using congrArg (fun f : StrongDual ℂ B ↦ f z) (E.map_smulₛₗ c x) }
  have hE'_apply (x : B) : E' x = E x := by simp [E']
  have hE'_symm_apply (f : StrongDual ℂ B) : E'.symm f = E.symm f := by simp [E']
  obtain ⟨S₁, _, hbound, hS₁_symm, hS₁_def, hS₁_ker⟩ :=
    exists_hermitian_of_conjEquiv E'
      (by simpa only [funext hE'_apply] using hcont)
      (by simpa only [funext hE'_symm_apply] using hcont_symm)
      (fun x y ↦ by simpa only [hE'_apply, hE_apply] using hker x y)
      (fun x y ↦ by simpa only [hE'_apply, hE_apply] using hrefl x y)
      (fun x ↦ by simpa only [hE'_apply, hE_apply] using hdef x)
  exact exists_hilbert_of_hermitian_bound hanti hinv S₁ hbound hS₁_symm hS₁_def hS₁_ker

/-! ### The real Kakutani–Mackey theorem -/

/-- **The real Kakutani–Mackey theorem.** An order-reversing involution of the closed-subspace
lattice of a real Banach space of rank at least three (finite- or infinite-dimensional) with
trivial intersections is the orthogonal complement of a complete real inner-product structure
transported along a continuous linear equivalence. -/
theorem kakutaniMackey_real {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (hB : 3 ≤ Module.rank ℝ B)
    (perp : ClosedSubmodule ℝ B → ClosedSubmodule ℝ B)
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : B ≃L[ℝ] H), ∀ (X : ClosedSubmodule ℝ B) (v : B),
        v ∈ perp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0 := by
  obtain ⟨σ, S, hSbij, hker, hrefl, hdef, hhyp⟩ :=
    exists_polarity_semilinearEquiv hB hanti hinv hdisj
  have hσ_id : (σ : ℝ →+* ℝ) = RingHom.id ℝ := by
    rw [Subsingleton.elim σ (RingEquiv.refl ℝ), RingEquiv.toRingHom_refl]
  let E' : B ≃ₗ⋆[ℝ] StrongDual ℝ B :=
    LinearEquiv.ofBijective
      { toFun := S, map_add' := S.map_add',
        map_smul' r x := by simp [hσ_id] } hSbij
  have hE'_apply (x : B) : E' x = S x := by simp [E']
  obtain ⟨hcont, hcont_symm⟩ :=
    E'.continuous_and_continuous_symm_of_image_ker RCLike.continuous_conj
      (by simpa only [funext hE'_apply] using hhyp)
  let h' : B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp
      ({ toFun := S, map_add' := S.map_add',
         map_smul' r x := by simp [hσ_id] } : B →ₗ[ℝ] StrongDual ℝ B)
  have hh'_apply (x y : B) : h' x y = S x y := by
    simp [h', ContinuousLinearMap.coeLM_apply]
  have hh'_refl : h'.IsRefl := fun x y hxy ↦ by
    rw [hh'_apply] at hxy ⊢
    exact hrefl x y hxy
  have hsymm (x y : B) : S x y = S y x := by
    rcases hh'_refl.isSymm_or_isAlt with hS | hA
    · simpa only [hh'_apply, RingHom.id_apply] using hS.eq x y
    · obtain ⟨x₀, hx₀⟩ := rank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_le (by norm_num) hB)
      have h0 : S x₀ x₀ = 0 := by simpa only [hh'_apply] using hA.self_eq_zero x₀
      exact (hx₀ ((hdef x₀).mp h0)).elim
  let e : B ≃L⋆[ℝ] StrongDual ℝ B := ContinuousLinearEquiv.mk E' hcont hcont_symm
  have he_apply (x : B) : (e : B →L⋆[ℝ] StrongDual ℝ B) x = S x := by
    simp [e, hE'_apply]
  have hanti_e : AntilipschitzWith ‖(e.symm : StrongDual ℝ B →L⋆[ℝ] B)‖₊
      (e : B →L⋆[ℝ] StrongDual ℝ B) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using e.antilipschitzWith
  exact exists_hilbert_of_hermitian_bound hanti hinv (e : B →L⋆[ℝ] StrongDual ℝ B)
    (fun x ↦ ContinuousLinearMap.bound_of_antilipschitz (e : B →L⋆[ℝ] StrongDual ℝ B) hanti_e x)
    (fun x y ↦ by simpa only [he_apply, star_trivial] using hsymm x y)
    (fun x hx ↦ by rw [he_apply]; exact mt (hdef x).mp hx)
    (fun x y ↦ by rw [he_apply]; exact hker x y)

/-! ### Sharpness of the rank hypothesis on `ℝ²` -/

section Sharpness

private abbrev R2 := Fin 2 → ℝ

private abbrev dotBilin : R2 →ₗ[ℝ] R2 →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ

private def euclidPerp (X : ClosedSubmodule ℝ R2) : ClosedSubmodule ℝ R2 :=
  ⟨X.toSubmodule.orthogonalBilin dotBilin, Submodule.isClosed_of_finiteDimensional _⟩

private lemma toSubmodule_euclidPerp (X : ClosedSubmodule ℝ R2) :
    (euclidPerp X).toSubmodule = X.toSubmodule.orthogonalBilin dotBilin := rfl

private lemma mem_euclidPerp_iff {X : ClosedSubmodule ℝ R2} {v : R2} :
    v ∈ euclidPerp X ↔ ∀ u ∈ X, dotProduct u v = 0 := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, toSubmodule_euclidPerp,
    Submodule.mem_orthogonalBilin]
  simp only [dotBilin, dotProductBilin_apply_apply, ClosedSubmodule.mem_toSubmodule_iff]

private lemma euclidPerp_disj (X : ClosedSubmodule ℝ R2) (v : R2) (hv : v ∈ X)
    (hvp : v ∈ euclidPerp X) : v = 0 :=
  dotProduct_self_eq_zero.mp (mem_euclidPerp_iff.mp hvp v hv)

private lemma euclidPerp_closedLine_eq {u w : R2} (hu0 : u ≠ 0) (hw0 : w ≠ 0)
    (horth : dotBilin u w = 0) :
    euclidPerp (closedLine ℝ u) = closedLine ℝ w := by
  apply ClosedSubmodule.toSubmodule_injective
  rw [toSubmodule_euclidPerp, toSubmodule_closedLine, toSubmodule_closedLine,
    Submodule.orthogonalBilin_span_singleton]
  refine LinearMap.ker_eq_span_singleton_of_finrank_eq_add_one
    (LinearMap.surjective_iff_ne_zero.mpr fun h0 ↦ hu0 ?_) (by simp [R2])
    (LinearMap.mem_ker.mpr horth) hw0
  exact Matrix.separatingLeft_dotProductBilin u (LinearMap.congr_fun h0)

private lemma euclidPerp_inv (X : ClosedSubmodule ℝ R2) : euclidPerp (euclidPerp X) = X := by
  apply ClosedSubmodule.toSubmodule_injective
  rw [toSubmodule_euclidPerp, toSubmodule_euclidPerp]
  exact Submodule.orthogonalBilin_orthogonalBilin_eq (σ := RingEquiv.refl ℝ) (B := dotBilin)
    X.toSubmodule (TauCeti.isSymm_dotProductBilin (R := ℝ) (ι := Fin 2)).isRefl
    Matrix.separatingLeft_dotProductBilin

private lemma closedLine_ne_of_det {u v : R2} (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    closedLine ℝ u ≠ closedLine ℝ v := fun h ↦ by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hdet
  have hu : u ∈ ℝ ∙ v := mem_closedLine_iff.mp (h ▸ self_mem_closedLine u)
  exact hdet (sub_eq_zero.mpr ((TauCeti.mem_span_singleton_iff_fin_two hv0).mp hu))

private lemma eq_zero_of_mem_closedLine_of_det {u w v : R2} (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0)
    (hu : v ∈ closedLine ℝ u) (hw : v ∈ closedLine ℝ w) : v = 0 := by
  by_contra hv
  exact closedLine_ne_of_det hdet
    ((closedLine_eq_of_mem_of_ne_zero hu hv).symm.trans (closedLine_eq_of_mem_of_ne_zero hw hv))

private noncomputable def twistSwap : ClosedSubmodule ℝ R2 ≃ ClosedSubmodule ℝ R2 := by
  classical
  exact Equiv.swap (closedLine ℝ (![0, 1] : R2)) (closedLine ℝ (![1, 1] : R2))

private noncomputable def twistedPerp : ClosedSubmodule ℝ R2 → ClosedSubmodule ℝ R2 :=
  twistSwap.conj euclidPerp

private lemma r2_10_ne : (![1, 0] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
private lemma r2_11_ne : (![1, 1] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
private lemma r2_01_ne : (![0, 1] : R2) ≠ 0 := by intro h; simpa using congrFun h 1
private lemma r2_1m1_ne : (![1, -1] : R2) ≠ 0 := by intro h; simpa using congrFun h 0

private lemma line_10_ne_11 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![1, 1] :=
  closedLine_ne_of_det (by norm_num)
private lemma line_10_ne_01 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![0, 1] :=
  closedLine_ne_of_det (by norm_num)
private lemma line_11_ne_1m1 : closedLine ℝ (![1, 1] : R2) ≠ closedLine ℝ ![1, -1] :=
  closedLine_ne_of_det (by norm_num)
private lemma line_01_ne_1m1 : closedLine ℝ (![0, 1] : R2) ≠ closedLine ℝ ![1, -1] :=
  closedLine_ne_of_det (by norm_num)

private lemma euclidPerp_line_10 :
    euclidPerp (closedLine ℝ (![1, 0] : R2)) = closedLine ℝ ![0, 1] :=
  euclidPerp_closedLine_eq r2_10_ne r2_01_ne (by simp [dotBilin, dotProduct])

private lemma euclidPerp_line_11 :
    euclidPerp (closedLine ℝ (![1, 1] : R2)) = closedLine ℝ ![1, -1] :=
  euclidPerp_closedLine_eq r2_11_ne r2_1m1_ne (by simp [dotBilin, dotProduct])

private lemma euclidPerp_line_01 :
    euclidPerp (closedLine ℝ (![0, 1] : R2)) = closedLine ℝ ![1, 0] := by
  rw [← euclidPerp_line_10, euclidPerp_inv]

private lemma euclidPerp_line_1m1 :
    euclidPerp (closedLine ℝ (![1, -1] : R2)) = closedLine ℝ ![1, 1] := by
  rw [← euclidPerp_line_11, euclidPerp_inv]

private lemma twistedPerp_line_10 :
    twistedPerp (closedLine ℝ ![1, 0]) = closedLine ℝ ![1, 1] := by
  classical
  rw [twistedPerp, Equiv.conj_apply]
  simp [twistSwap, Equiv.swap_apply_of_ne_of_ne line_10_ne_01 line_10_ne_11, euclidPerp_line_10]

private lemma twistedPerp_line_11 :
    twistedPerp (closedLine ℝ ![1, 1]) = closedLine ℝ ![1, 0] := by
  classical
  rw [twistedPerp, Equiv.conj_apply]
  simp [twistSwap, euclidPerp_line_01, Equiv.swap_apply_of_ne_of_ne line_10_ne_01 line_10_ne_11]

private lemma twistedPerp_line_01 :
    twistedPerp (closedLine ℝ ![0, 1]) = closedLine ℝ ![1, -1] := by
  classical
  rw [twistedPerp, Equiv.conj_apply]
  simp [twistSwap, euclidPerp_line_11,
    Equiv.swap_apply_of_ne_of_ne line_01_ne_1m1.symm line_11_ne_1m1.symm]

private lemma twistedPerp_line_1m1 :
    twistedPerp (closedLine ℝ ![1, -1]) = closedLine ℝ ![0, 1] := by
  classical
  rw [twistedPerp, Equiv.conj_apply]
  simp [twistSwap, Equiv.swap_apply_of_ne_of_ne line_01_ne_1m1.symm line_11_ne_1m1.symm,
    euclidPerp_line_1m1]

private lemma twistedPerp_of_ne {X : ClosedSubmodule ℝ R2}
    (h0 : X ≠ closedLine ℝ ![1, 0]) (h1 : X ≠ closedLine ℝ ![1, 1])
    (h2 : X ≠ closedLine ℝ ![0, 1]) (h3 : X ≠ closedLine ℝ ![1, -1]) :
    twistedPerp X = euclidPerp X := by
  classical
  have hne01 : euclidPerp X ≠ closedLine ℝ ![0, 1] := fun h ↦
    h0 (by rw [← euclidPerp_inv X, h, euclidPerp_line_01])
  have hne11 : euclidPerp X ≠ closedLine ℝ ![1, 1] := fun h ↦
    h3 (by rw [← euclidPerp_inv X, h, euclidPerp_line_11])
  rw [twistedPerp, Equiv.conj_apply]
  simp [twistSwap, Equiv.swap_apply_of_ne_of_ne h2 h1, Equiv.swap_apply_of_ne_of_ne hne01 hne11]

private lemma twistedPerp_bot : twistedPerp ⊥ = ⊤ := by
  have hne {u : R2} (hu : u ≠ 0) : (⊥ : ClosedSubmodule ℝ R2) ≠ closedLine ℝ u := fun h ↦ by
    have hmem : u ∈ closedLine ℝ u := self_mem_closedLine u
    rw [← h] at hmem; exact hu (ClosedSubmodule.mem_bot.mp hmem)
  rw [twistedPerp_of_ne (hne r2_10_ne) (hne r2_11_ne) (hne r2_01_ne) (hne r2_1m1_ne)]
  ext v; simp [mem_euclidPerp_iff]

private lemma twistedPerp_inv (X : ClosedSubmodule ℝ R2) : twistedPerp (twistedPerp X) = X := by
  have hff : euclidPerp ∘ euclidPerp = id := funext euclidPerp_inv
  have hcomp : twistedPerp ∘ twistedPerp = id := by
    rw [twistedPerp, ← Equiv.conj_comp, hff]
    ext Y
    simp
  exact congrFun hcomp X

private lemma twistedPerp_top : twistedPerp ⊤ = ⊥ := by
  simpa only [twistedPerp_bot] using twistedPerp_inv ⊥

private lemma twistedPerp_anti (X Y : ClosedSubmodule ℝ R2) (h : X ≤ Y) :
    twistedPerp Y ≤ twistedPerp X := by
  by_cases hX : X = ⊥
  · subst hX; rw [twistedPerp_bot]; exact le_top
  by_cases hY : Y = ⊤
  · subst hY; rw [twistedPerp_top]; exact bot_le
  have hXpos : 1 ≤ Module.finrank ℝ X.toSubmodule :=
    Submodule.one_le_finrank_iff.mpr fun h0 ↦ hX (ClosedSubmodule.toSubmodule_eq_bot.mp h0)
  have hYlt : Module.finrank ℝ Y.toSubmodule < 2 := by
    have htop : Y.toSubmodule ≠ ⊤ := fun h0 ↦ hY (ClosedSubmodule.toSubmodule_eq_top.mp h0)
    simpa [R2] using Submodule.finrank_lt htop
  have hle_sub := ClosedSubmodule.toSubmodule_le_toSubmodule.mpr h
  rw [ClosedSubmodule.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle_sub (by omega))]

private lemma twistedPerp_disj (X : ClosedSubmodule ℝ R2) (v : R2) (hv : v ∈ X)
    (hvp : v ∈ twistedPerp X) : v = 0 := by
  by_cases h0 : X = closedLine ℝ ![1, 0]
  · rw [h0] at hv hvp; rw [twistedPerp_line_10] at hvp
    exact eq_zero_of_mem_closedLine_of_det (by norm_num) hv hvp
  by_cases h1 : X = closedLine ℝ ![1, 1]
  · rw [h1] at hv hvp; rw [twistedPerp_line_11] at hvp
    exact eq_zero_of_mem_closedLine_of_det (by norm_num) hv hvp
  by_cases h2 : X = closedLine ℝ ![0, 1]
  · rw [h2] at hv hvp; rw [twistedPerp_line_01] at hvp
    exact eq_zero_of_mem_closedLine_of_det (by norm_num) hv hvp
  by_cases h3 : X = closedLine ℝ ![1, -1]
  · rw [h3] at hv hvp; rw [twistedPerp_line_1m1] at hvp
    exact eq_zero_of_mem_closedLine_of_det (by norm_num) hv hvp
  rw [twistedPerp_of_ne h0 h1 h2 h3] at hvp
  exact euclidPerp_disj X v hv hvp

private lemma exists_ortho_map_fin_two {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : R2 ≃L[ℝ] H)
    (he : ∀ (X : ClosedSubmodule ℝ R2) (v : R2),
      v ∈ twistedPerp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0) :
    ∃ J : R2 →ₗ[ℝ] R2,
      (∀ v, J v ∈ twistedPerp (closedLine ℝ v)) ∧ (∀ v, v ≠ 0 → J v ≠ 0) := by
  have : Fact (Module.finrank ℝ H = 2) :=
    ⟨e.toLinearEquiv.finrank_eq.symm.trans (by simp [R2])⟩
  let o : Orientation ℝ H (Fin 2) := ((Pi.basisFun ℝ (Fin 2)).map e.toLinearEquiv).orientation
  let J : R2 ≃ₗ[ℝ] R2 :=
    e.toLinearEquiv.trans (o.rightAngleRotation.toLinearEquiv.trans e.toLinearEquiv.symm)
  refine ⟨J.toLinearMap, fun v ↦ ?_, fun v hv ↦ (map_ne_zero_iff J J.injective).mpr hv⟩
  rw [he]
  intro u hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (mem_closedLine_iff.mp hu)
  have hJv : e (J v) = o.rightAngleRotation (e v) := by simp [J]
  rw [LinearEquiv.coe_toLinearMap, map_smul, inner_smul_left, hJv, real_inner_comm,
    o.inner_rightAngleRotation_self, mul_zero]

private lemma not_realized_twistedPerp {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : R2 ≃L[ℝ] H)
    (he : ∀ (X : ClosedSubmodule ℝ R2) (v : R2),
      v ∈ twistedPerp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0) : False := by
  obtain ⟨J, hJ_orth, hJ_ne⟩ := exists_ortho_map_fin_two e he
  let e0 : R2 := ![1, 0]
  let e1 : R2 := ![0, 1]
  have hJe0 : J e0 ∈ closedLine ℝ (![1, 1] : R2) := by
    simpa only [e0, twistedPerp_line_10] using hJ_orth e0
  have hJe1 : J e1 ∈ closedLine ℝ (![1, -1] : R2) := by
    simpa only [e1, twistedPerp_line_01] using hJ_orth e1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (mem_closedLine_iff.mp hJe0)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (mem_closedLine_iff.mp hJe1)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hJ_ne e0 r2_10_ne (by simpa using ha.symm)
  have hsum : e0 + e1 = (![1, 1] : R2) := by ext i; fin_cases i <;> simp [e0, e1]
  have hJsum : J (![1, 1] : R2) ∈ closedLine ℝ e0 := by
    simpa only [twistedPerp_line_11] using hJ_orth ![1, 1]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_closedLine_iff.mp hJsum)
  have hab : a = b := by
    have heq : a • (![1, 1] : R2) + b • (![1, -1] : R2) = c • e0 := by
      calc a • (![1, 1] : R2) + b • (![1, -1] : R2) = J e0 + J e1 := by rw [ha, hb]
        _ = J (e0 + e1) := (map_add J e0 e1).symm
        _ = J (![1, 1] : R2) := by rw [hsum]
        _ = c • e0 := hc.symm
    have h1 := congrFun heq 1; simp [e0] at h1; linarith
  have h12 : e0 + (2 : ℝ) • e1 = (![1, 2] : R2) := by ext i; fin_cases i <;> simp [e0, e1]
  have hJ12 : J (![1, 2] : R2) ∈ euclidPerp (closedLine ℝ ![1, 2]) := by
    have := hJ_orth ![1, 2]
    rwa [twistedPerp_of_ne (closedLine_ne_of_det (by norm_num))
      (closedLine_ne_of_det (by norm_num)) (closedLine_ne_of_det (by norm_num))
      (closedLine_ne_of_det (by norm_num))] at this
  have heq : dotProduct ![1, 2] (J (![1, 2] : R2)) = 0 :=
    mem_euclidPerp_iff.mp hJ12 ![1, 2] (self_mem_closedLine _)
  have hJ12_val : J (![1, 2] : R2) = ![3 * a, -a] := by
    rw [← h12, map_add, map_smul, ← ha, ← hb, ← hab]; ext i; fin_cases i <;> simp <;> ring
  rw [hJ12_val] at heq; simp [dotProduct] at heq; exact ha0 (by linarith)

/-- **Sharpness of the rank hypothesis in the real Kakutani–Mackey theorem.** On `ℝ²`, there
exists an order-reversing involution of the closed-subspace lattice with trivial intersections
that is not the orthogonal complement of any inner product. -/
theorem exists_orthocomplementation_not_inner_fin_two :
    ∃ (perp : ClosedSubmodule ℝ (Fin 2 → ℝ) → ClosedSubmodule ℝ (Fin 2 → ℝ)),
      (∀ X Y, X ≤ Y → perp Y ≤ perp X) ∧ (∀ X, perp (perp X) = X) ∧
      (∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) ∧
      ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (e : (Fin 2 → ℝ) ≃L[ℝ] H), ∀ (X : ClosedSubmodule ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
          v ∈ perp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0 :=
  ⟨twistedPerp, twistedPerp_anti, twistedPerp_inv, twistedPerp_disj,
    fun ⟨_, _, _, e, he⟩ ↦ not_realized_twistedPerp e he⟩

end Sharpness

end TauCeti
