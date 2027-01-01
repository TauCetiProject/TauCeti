/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
public import TauCeti.RingTheory.WittVector.Truncated.FixedBasis.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.WittVector.Truncated.Truncation

/-!
# Lifting fixed bases of projective Frobenius modules over truncated Witt vectors

A fixed basis over a positive truncation first guarantees that the underlying finite
projective module is free. In any auxiliary basis we can then apply
`Matrix.exists_etale_lift_frobeniusFixedBasis`. Equality of the reduced vectors is stated in the
common scalar extension, independently of that auxiliary basis.
-/

public section

open Module TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

open TruncatedWittVector

/-- **Lifting a prescribed fixed basis of a finite projective Witt module.** After a
faithfully flat finite étale extension `S` of the coefficient ring `R`, the prescribed
basis over `W_m(R)` lifts to a fixed basis over `W_n(S)`. The two bases agree vector by
vector over `W_m(S)`, via truncation `π` on one side and coefficient change `j` on the other. -/
theorem exists_etale_lift_fixedBasis {p a m n : ℕ} [hp : Fact p.Prime]
    {R : Type u} [CommRing R] [CharP R p] {ι : Type*}
    (ha : a ≠ 0) (hm : 0 < m) (h : m ≤ n)
    (M : FrobeniusModuleCat (map (p := p) n (iterateFrobenius R p a)))
    [Module.Finite (TruncatedWittVector p n R) M.carrier]
    [Module.Projective (TruncatedWittVector p n R) M.carrier] :
    let t := truncate (p := p) (R := R) h
    letI := t.toAlgebra
    let N := (extendScalars (σ' := map m (iterateFrobenius R p a)) t
      (by ext x i; simp [t])).obj M
    ∀ b₀ : Basis ι (TruncatedWittVector p m R) N.carrier,
      (∀ i, N.frobenius (b₀ i) = b₀ i) →
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
        (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
        let f := map (p := p) n (algebraMap R S)
        letI := f.toAlgebra
        let P := (extendScalars (σ' := map n (iterateFrobenius S p a)) f
          (by ext x i; simp [f, iterateFrobenius_def])).obj M
        let g := map (p := p) m (algebraMap R S)
        letI := (g.comp t).toAlgebra
        let π : TruncatedWittVector p n S →ₐ[TruncatedWittVector p n R]
            TruncatedWittVector p m S :=
          { truncate h with commutes' := fun x ↦ (map_truncate h (algebraMap R S) x).symm }
        let j : TruncatedWittVector p m R →ₐ[TruncatedWittVector p n R]
            TruncatedWittVector p m S := { g with commutes' := fun _ ↦ rfl }
        ∃ c : Basis ι (TruncatedWittVector p n S) P.carrier,
          (∀ i, P.frobenius (c i) = c i) ∧
          ∀ i, π.toLinearMap.rTensor M.carrier (c i) = j.toLinearMap.rTensor M.carrier (b₀ i) := by
  classical
  intro t N b₀ hfix
  let := t.toAlgebra
  have : NeZero m := ⟨hm.ne'⟩
  have : Nontrivial (TruncatedWittVector p m R) :=
    CharP.nontrivial_of_char_ne_one (v := p ^ m) (Nat.one_lt_pow hm.ne' hp.out.one_lt).ne'
  -- The carriers of N and P unfold to tensor products. Use the bases directly
  -- to keep the dependent module structures aligned throughout scalar extension.
  have : Module.Free (TruncatedWittVector p m R)
      (TruncatedWittVector p m R ⊗[TruncatedWittVector p n R] M.carrier) := .of_basis b₀
  have : Module.Free (TruncatedWittVector p n R) M.carrier :=
    Module.free_of_free_tensorProduct_of_ker_le_jacobson (S := TruncatedWittVector p m R)
      (truncate_surjective h) (RingHom.ker_le_jacobson_of_isLocalHom t)
  let b' := Module.Free.chooseBasis (TruncatedWittVector p n R) M.carrier
  let b := b'.reindex ((b'.baseChange (TruncatedWittVector p m R)).indexEquiv b₀)
  have : Nontrivial (TruncatedWittVector p n R) := t.domain_nontrivial
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let bm := b.baseChange (TruncatedWittVector p m R)
  obtain ⟨S, _, _, _, _, _, _, Y, hY, hAY, htY⟩ :=
    Matrix.exists_etale_lift_frobeniusFixedBasis ha hm h ((M.systemMatrix b)⁻¹).val
      (bm.toMatrix b₀) (@isUnit_of_invertible _ _ _ (bm.invertibleToMatrix b₀))
      ((M.forall_extendScalars_frobenius_eq_self_iff b t (σ' := map m (iterateFrobenius R p a))
        (by ext x i; simp [t]) b₀).mp hfix)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  intro f P g π j
  let := f.toAlgebra
  let := (g.comp t).toAlgebra
  let d := b.baseChange (TruncatedWittVector p n S)
  let c := d.map (Y.toLinearEquiv d ((Matrix.isUnit_iff_isUnit_det Y).mp hY))
  have hc : d.toMatrix c = Y := by
    have hcoe : ⇑c = ⇑(Matrix.toLin d d Y) ∘ ⇑d := by
      funext i
      simp only [c, Basis.map_apply, Matrix.toLinearEquiv_apply, Function.comp_apply]
    rw [hcoe, ← LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_toLin]
  refine ⟨c, ?_, fun i ↦ ?_⟩
  · apply (M.forall_extendScalars_frobenius_eq_self_iff b f
      (σ' := map n (iterateFrobenius S p a))
      (by ext x i; simp [f, iterateFrobenius_def]) c).mpr
    rw [hc]
    simpa only [f, RingHom.mapMatrix_apply] using hAY
  · refine (b.baseChange (TruncatedWittVector p m S)).ext_elem fun k ↦ ?_
    rw [LinearMap.rTensor_def, LinearMap.rTensor_def]
    refine (b.map_baseChange_repr π.toLinearMap (c i) k).symm.trans
      (Eq.trans ?_ (b.map_baseChange_repr j.toLinearMap (b₀ i) k))
    rw [← hc, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at htY
    have he := Matrix.ext_iff.mpr htY k i
    rw [Matrix.map_apply, Matrix.map_apply, Basis.toMatrix_apply, bm.toMatrix_apply b₀ k i] at he
    simpa only [AlgHom.toLinearMap_apply, π, j, g, AlgHom.coe_mk, bm, d] using he

end TauCeti.FrobeniusModuleCat
