-- This is the AI-owned root of the TauCeti mathematics library.
--
-- The lakefile's `globs = ["TauCeti.*"]` determines the library's build scope, and
-- the axiom audit enumerates the source tree. The import below includes the matrix
-- application of the Jordan star map API.

module

import TauCeti.Algebra.Star.Jordan.Matrix
import TauCeti.Analysis.Convolution.RightArgument
